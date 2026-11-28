import Lower.Basic

/-!
# The lowering compiler: proofs

A Lean proof of `P` in a context of hypotheses `h₁ … hₙ` lowers to an MM1
proof term of `G -> P`, where `G` is `T. /\ h₁ /\ … /\ hₙ` (left-nested), in
peano's deduction style (`settheory/zfbase.mm1`):

* a hypothesis is a projection of `G` (`anr`, `anwl anr`, …);
* `fun (h : P) => b` is `exp`, `fun (x : V) => b` is `iald`;
* application to a proof is `mpd` (or `absurd` for a negation), application
  to a term `t : V` instantiates `A. x P` at the class of `t`: by `eale` when
  that is a variable, and through `isset` (`eexda`, `mpi`) otherwise;
* `∃`/`∧`/`∨`/`↔`/`False` introduction and elimination are the
  corresponding lemmas;
* rewriting (`Eq.rec`, `Eq.mpr`, `congrArg`, instantiation) is `eqv`, which
  proves `H -> (P <-> Q)` for `Q` obtained from `P` by substituting classes
  for variables and renaming bound variables, from the bridge's congruence
  lemmas and `cbvald`/`cbvexd`.

Expressions are lowered with globally fresh bound-variable names; `eqv`
reconciles two lowerings of the same Lean type, which differ by renaming.
-/

namespace Lower

open Lean Meta

/-- A lowered proof: the MM1 term proves `G -> stmt` in the current context. -/
structure Pf where
  stmt : M
  pf : String
  deriving Inhabited

structure PCtx where
  V : Expr
  /-- lowered expressions, so that the same Lean expression (in the same
  context) is always the same MM0 expression: fewer bound variables (MM0
  allows 55 per theorem) and fewer renamings -/
  cache : IO.Ref (Std.HashMap (Expr × Bool) M)
  sets : List (FVarId × String) := []
  props : List (FVarId × String) := []
  hyps : Array (FVarId × M) := #[]

abbrev PM := ReaderT PCtx (StateRefT Nat MetaM)

def freshP (base : String := "v") : PM String :=
  modifyGet fun n => (s!"{base}{n}", n + 1)

def PCtx.G (c : PCtx) : M := c.hyps.foldl (fun g (_, h) => wa g h) wtru

/-- The projection of `G` onto the hypothesis `k` places from the end. -/
def proj : Nat → String
  | 0 => "anr"
  | k + 1 => s!"(anwl {proj k})"

def isV (ty : Expr) : PM Bool := do
  let c ← read
  if ty == c.V then return true
  isDefEq ty c.V

/-- Is `t` a proof (its type a proposition)? -/
def isProof (t : Expr) : PM Bool := do
  try Meta.isProof t catch _ => return false

/-- Is a theorem generic in a function or predicate on `V` (a binder of
function type that is not a hypothesis)? Such theorems are inlined at each use. -/
def isGeneric (ty : Expr) : MetaM Bool :=
  forallTelescope ty fun xs _ => xs.anyM fun x => do
    let t ← inferType x
    -- a function or predicate on `V`, or a proposition variable
    return (t.isForall && !(← Meta.isProp t)) || t.isProp

/-! ## Expressions -/

def classHeads : List String := ["cv", "upc", "unc", "pwc", "gch", "ab", "imgc"]

/-- Substitute `r` for the variable `x` (as `cv x`, and as a bare variable). -/
partial def M.subst : M → String → M → M
  | .app "cv" [.var y], x, r => if y == x then r else .app "cv" [.var y]
  | .var y, x, r => if y == x then (match r with | .app "cv" [v] => v | _ => .var y) else .var y
  | .app f as, x, r => .app f (as.map (M.subst · x r))

/-- Substitute `r` for the (propositional) variable `x`. -/
partial def M.substVar : M → String → M → M
  | .var y, x, r => if y == x then r else .var y
  | .app f as, x, r => .app f (as.map (M.substVar · x r))

/-- Expand a constant applied to arguments by its definition (whatever its
reducibility: con-leche marks its interface operators `irreducible`). -/
def deltaExpand? (e : Expr) : MetaM (Option Expr) := do
  let .const c lvls := e.getAppFn | return none
  let some (.defnInfo d) := (← getEnv).find? c | return none
  return some ((d.value.instantiateLevelParams d.levelParams lvls).beta e.getAppArgs)

/-- Rename the variable `x` to `y` everywhere. -/
partial def M.rename (x y : String) : M → M
  | .var z => .var (if z == x then y else z)
  | .app f as => .app f (as.map (M.rename x y))

/-- Rename every bound variable to a fresh one. -/
partial def M.freshen (fresh : String → StateRefT Nat MetaM String) : M → StateRefT Nat MetaM M
  | .app f [.var x, b] =>
    if f == "al" || f == "ex" || f == "ab" then do
      let y ← fresh x
      return .app f [.var y, ← M.freshen fresh (M.rename x y b)]
    else return .app f [.var x, ← M.freshen fresh b]
  | .app f as => return .app f (← as.mapM (M.freshen fresh))
  | .var x => return .var x

mutual
partial def lP (e : Expr) : PM M := do
  let e ← instantiateMVars e
  let r := (← read).cache
  if let some m := (← r.get)[(e, true)]? then return m
  let m ← lPRaw e
  r.modify (·.insert (e, true) m)
  return m

partial def lC (e : Expr) : PM M := do
  let e ← instantiateMVars e
  let r := (← read).cache
  if let some m := (← r.get)[(e, false)]? then return m
  let m ← lCRaw e
  r.modify (·.insert (e, false) m)
  return m

partial def lPRaw (e : Expr) : PM M := do
  let e := (← instantiateMVars e).headBeta
  match e with
  | .mdata _ b => lP b
  | .forallE n ty body bi =>
    if ← isV ty then
      withLocalDecl n bi ty fun x => do
        let nm ← freshP (baseName n)
        withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
          return wal nm (← lP (body.instantiate1 x))
    else
      if body.hasLooseBVar 0 then throwError "dependent implication: {e}"
      return wi (← lP ty) (← lP (body.lowerLooseBVars 1 1))
  | _ =>
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn, args.size with
  | .const ``True _, 0 => return wtru
  | .const ``False _, 0 => return wfal
  | .const ``Not _, 1 => return wn (← lP args[0]!)
  | .const ``And _, 2 => return wa (← lP args[0]!) (← lP args[1]!)
  | .const ``Or _, 2 => return wo (← lP args[0]!) (← lP args[1]!)
  | .const ``Iff _, 2 => return wb (← lP args[0]!) (← lP args[1]!)
  | .const ``Eq _, 3 =>
    if ← isV args[0]! then return wceq (← lC args[1]!) (← lC args[2]!)
    -- equality of propositions is the biconditional
    if args[0]!.isProp then return wb (← lP args[1]!) (← lP args[2]!)
    -- equality of functions on `V` is pointwise
    if let .forallE n dom _ _ := (← whnf args[0]!) then
      if ← isV dom then
        return ← withLocalDecl n .default dom fun x => do
          let nm ← freshP (baseName n)
          withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
            let l := (mkApp args[1]! x).headBeta; let r := (mkApp args[2]! x).headBeta
            if (← inferType l).isProp then return wal nm (wb (← lP l) (← lP r))
            return wal nm (wceq (← lC l) (← lC r))
    throwError "equality at an unsupported type: {e}"
  | .const ``Ne _, 3 => return wn (wceq (← lC args[1]!) (← lC args[2]!))
  | .const ``Exists _, 2 =>
    lambdaTelescope args[1]! fun xs body => do
      let #[x] := xs | throwError "Exists of a non-unary lambda: {e}"
      let nm ← freshP (baseName (← x.fvarId!.getUserName))
      withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
        return wex nm (← lP body)
  | .const `ConLeche.SetTheory.Mem _, 4 => return wcel (← lC args[2]!) (← lC args[3]!)
  | .fvar id, 0 =>
    match (← read).props.lookup id with
    | some x => return .var x
    | none => throwError "free variable is not a proposition: {e}"
  | .const c _, _ =>
    -- con-leche's propositional definitions are expanded
    match ← deltaExpand? e with
    | some e' => lP e'
    | none => throwError "unsupported proposition: {e}"
  | _, _ => throwError "unsupported proposition: {e}"

partial def lCRaw (e : Expr) : PM M := do
  let e := (← instantiateMVars e).headBeta
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .mdata _ b => lC (mkAppN b args)
  | .fvar id =>
    unless args.isEmpty do throwError "applied free variable: {e}"
    match (← read).sets.lookup id with
    | some x => return cv x
    | none => throwError "free variable is not a set: {e}"
  | .const ``ite _ =>
    if args.size != 5 then throwError "ite: {e}"
    return .app "ifc" [← lP args[1]!, ← lC args[3]!, ← lC args[4]!]
  | .const ``dite _ =>
    if args.size != 5 then throwError "dite: {e}"
    -- the branches' proof arguments only occur in proofs, which are not lowered here
    let br (f : Expr) : PM M := do lambdaTelescope (← etaExpand f) fun _ b => lC b
    return .app "ifc" [← lP args[1]!, ← br args[3]!, ← br args[4]!]
  | .const `ConLeche.SetTheory.image _ =>
    if args.size != 4 then throwError "image: {e}"
    lambdaTelescope (← etaExpand args[2]!) fun xs body => do
      let #[x] := xs | throwError "image of a non-unary function"
      let y ← freshP "y"
      withReader (fun c => { c with sets := (x.fvarId!, y) :: c.sets }) do
        return .app "imgc" [.var y, ← lC body, ← lC args[3]!]
  | .const ``Classical.choose _ =>
    -- `Classical.choose (h : ∃ x, p x)` is `gch {x | p}`
    lambdaTelescope args[1]! fun xs body => do
      let #[x] := xs | throwError "choose of a non-unary predicate: {e}"
      let nm ← freshP (baseName (← x.fvarId!.getUserName))
      withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
        return .app "gch" [.app "ab" [.var nm, ← lP body]]
  | .const c _ =>
    match opTable.lookup c with
    | some t => return .app t (← (dropUnivInst args).toList.mapM lC)
    | none =>
      -- con-leche's definitions are expanded
      match ← deltaExpand? e with
      | some e' => lC e'
      | none => throwError "unsupported set constant {c}"
  | _ => throwError "unsupported set term: {e}"
end

/-! ## Equivalence proofs -/

/-- The congruence lemma (deduction form, one hypothesis per argument) of an
MM0 term. -/
def eqdFor : String → Option String
  | "im" => "imeqd" | "not" => "noteqd" | "an" => "aneqd" | "or" => "oreqd"
  | "iff" => "bieqd" | "wcel" => "wceleqd" | "eqs" => "eqseqd"
  | "upc" => "upceqd" | "unc" => "unceqd" | "pwc" => "pwceqd" | "gch" => "gcheqd" | "ifc" => "ifceqd"
  | _ => none

def isClass : M → Bool
  | .app f _ => classHeads.contains f
  | .var _ => false

/-- `eqv s P Q`: a proof of `H -> (P <-> Q)` (or `H -> P == Q` for classes),
where each `(x, C, p)` in `s` says that `p` proves `H -> cv x == C`, and `Q` is
`P` with the `cv x` replaced and bound variables possibly renamed. -/
partial def eqv (s : List (String × M × String)) (P Q : M) : PM String := do
  if P == Q && (P.vars.all fun v => !(s.any (·.1 == v))) then
    return if isClass P then "eqsidd" else "biidd"
  match P, Q with
  | .app "im" [A, F], .app "not" [B] =>
    if F == wfal then return s!"(bitrd {← eqv s (wi A wfal) (wi B wfal)} (a1i imfal))"
    throwError "eqv: {P} vs {Q}"
  | .app "not" [A], .app "im" [B, F] =>
    if F == wfal then return s!"(bitr4d {← eqv s (wn A) (wn B)} (a1i imfal))"
    throwError "eqv: {P} vs {Q}"
  | .app "cv" [.var x], _ =>
    match s.find? (·.1 == x) with
    | some (_, C, p) =>
      if C == Q then return p
      throwError "eqv: {x} is replaced by {C}, not {Q}"
    | none => if P == Q then return "eqsidd" else throwError "eqv: {P} vs {Q}"
  | .app "al" [.var x, P1], .app "al" [.var y, Q1] =>
    if x == y then return s!"(!! aleqd {x} {← eqv s P1 Q1})"
    let s' := (x, cv y, "(syl cveq anr)") :: s.map fun (v, C, p) => (v, C, s!"(anwl {p})")
    return s!"(!! cbvald {x} {y} {← eqv s' P1 Q1})"
  | .app "imgc" [.var x, F1, A1], .app "imgc" [.var y, F2, A2] =>
    if x == y then return s!"(!! imgceqd {x} {← eqv s F1 F2} {← eqv s A1 A2})"
    let s' := (x, cv y, "(syl cveq anr)") :: s.map fun (v, C, p) => (v, C, s!"(anwl {p})")
    return s!"(!! cbvimgcd {x} {y} {← eqv s' F1 F2} {← eqv s A1 A2})"
  | .app "ab" [.var x, P1], .app "ab" [.var y, Q1] =>
    if x == y then return s!"(!! abeqd {x} {← eqv s P1 Q1})"
    let s' := (x, cv y, "(syl cveq anr)") :: s.map fun (v, C, p) => (v, C, s!"(anwl {p})")
    return s!"(!! cbvabd {x} {y} {← eqv s' P1 Q1})"
  | .app "ex" [.var x, P1], .app "ex" [.var y, Q1] =>
    if x == y then return s!"(!! exeqd {x} {← eqv s P1 Q1})"
    let s' := (x, cv y, "(syl cveq anr)") :: s.map fun (v, C, p) => (v, C, s!"(anwl {p})")
    return s!"(!! cbvexd {x} {y} {← eqv s' P1 Q1})"
  | .app f as, .app g bs =>
    if f != g || as.length != bs.length then throwError "eqv: {P} vs {Q}"
    match eqdFor f with
    | some l =>
      let ps ← (as.zip bs).mapM fun (a, b) => eqv s a b
      return s!"({l} {" ".intercalate ps})"
    | none => throwError "eqv: no congruence lemma for {f}"
  | _, _ => throwError "eqv: {P} vs {Q}"

/-- A proof of `isset C`. -/
partial def issetPf (C : M) (w : String := "") : PM String := do
  match C with
  | .app "cv" [.var _] => return "cvset"
  | .app "upc" [A, B] => return s!"(ax_mp (ax_mp upcsetc {← issetPf A}) {← issetPf B})"
  | .app "unc" [A] => return s!"(ax_mp uncsetc {← issetPf A})"
  | .app "gch" [_] => do
    let w' ← if w.isEmpty then freshP "w" else pure w
    return s!"(!! ax_gch1 {w'})"
  | .app "pwc" [A] => return s!"(ax_mp pwcsetc {← issetPf A})"
  | .app "ifc" [_, A, B] => return s!"(ax_mp (ax_mp ifcset {← issetPf A}) {← issetPf B})"
  | .app "imgc" [_, _, A] => return s!"(ax_mp imgcset {← issetPf A})"
  | _ => throwError "isset: unsupported class {C}"

/-! ## Proofs -/

/-- Turn a proof of `G -> P` into one of `G -> Q`, for `Q` equal to `P` up to
renaming bound variables (or `~a` against `a -> F.`). -/
def coerce (p : Pf) (Q : M) : PM Pf := do
  if p.stmt == Q then return p
  match p.stmt, Q with
  | .app "im" [a, f], .app "not" [b] =>
    if f == wfal then
      let p' := { stmt := wn a, pf := s!"(sylib imfal {p.pf})" }
      if a == b then return p'
      return { stmt := Q, pf := s!"(mpbid (a1i (trud {← eqv [] (wn a) Q})) {p'.pf})" }
  | .app "not" [a], .app "im" [b, f] =>
    if f == wfal then
      let p' := { stmt := wi a wfal, pf := s!"(sylibr imfal {p.pf})" }
      if a == b then return p'
      return { stmt := Q, pf := s!"(mpbid (a1i (trud {← eqv [] (wi a wfal) Q})) {p'.pf})" }
  | _, _ => pure ()
  -- the same up to renaming
  let e ← eqv [] p.stmt Q
  return { stmt := Q, pf := s!"(mpbid (a1i (trud {e})) {p.pf})" }

/-- The bound variables of a statement, in order (for `!!`). -/
partial def binders : M → List String
  | .app "al" [.var x, b] | .app "ex" [.var x, b] | .app "ab" [.var x, b] => x :: binders b
  | .app _ as => as.foldl (fun acc a => acc ++ binders a) []
  | .var _ => []

/-- con-leche theorems whose MM0 proofs are written by hand in
`settheory/bridge.mm1` (under their lowered statement), not lowered. -/
def handPorted : List Name := [`ConLeche.SetTheory.empty_exists]

/-- The MM0 name of a con-leche theorem. -/
def mm0Name (c : Name) : String :=
  "cl_" ++ ((c.toString.replace "ConLeche.SetTheory." "").replace "." "_")

mutual
/-- Instantiate a proof of `G -> A. x P` at the term `t : V`. -/
partial def inst (p : Pf) (x : String) (P : M) (t : Expr) : PM Pf := do
  try inst' p x P t catch ex => throwError "instantiating {x} in {P}: {ex.toMessageData}"

partial def inst' (p : Pf) (x : String) (P : M) (t : Expr) : PM Pf := do
  let C ← lC t
  match C with
  | .app "cv" [.var y] =>
    let e ← eqv [(x, C, "cveq")] P (P.subst x C)
    return { stmt := P.subst x C, pf := s!"(syl (!! eale {x} {e}) {p.pf})" }
  | _ =>
    let w ← freshP "w"
    let Pw := P.subst x (cv w)
    let ew ← eqv [(x, cv w, "cveq")] P Pw
    let e2 ← eqv [(w, C, "id")] Pw (P.subst x C)
    let step := s!"(mpbid (anwr {e2}) (anwl (syl (!! eale {x} {ew}) {p.pf})))"
    return { stmt := P.subst x C, pf := s!"(mpi {← issetPf C w} (!! eexda {w} {step}))" }

/-- Apply a lowered proof to Lean arguments. -/
partial def applyArgs (p : Pf) : List Expr → PM Pf
  | [] => return p
  | a :: as => do
    match p.stmt with
    | .app "al" [.var x, P] => applyArgs (← inst p x P a) as
    | .app "im" [A, B] =>
      let pa ← coerce (← lPf a) A
      applyArgs { stmt := B, pf := s!"(mpd {pa.pf} {p.pf})" } as
    | .app "not" [A] =>
      let pa ← coerce (← lPf a) A
      applyArgs { stmt := wfal, pf := s!"(sylc absurd {p.pf} {pa.pf})" } as
    | s => throwError "cannot apply a proof of {s} to {a}"

/-- Lower the minor premise `fun (a : V) (h : P a) => b` of an `∃`
elimination, given the major premise's proof of `G -> E. x P`. -/
partial def existsElim (major : Pf) (minor : Expr) : PM Pf := do
  let .app "ex" [.var x, P] := major.stmt | throwError "∃-elimination of {major.stmt}"
  lambdaTelescope minor fun ys body => do
    let #[a, h] := ys | throwError "∃-elimination minor premise: {minor}"
    let y ← freshP (baseName (← a.fvarId!.getUserName))
    let T := P.rename x y
    withReader (fun c => { c with sets := (a.fvarId!, y) :: c.sets, hyps := c.hyps.push (h.fvarId!, T) }) do
      let r ← lPf body
      let ren ← eqv [(x, cv y, "cveq")] P T
      let major' := s!"(sylib (!! cbvex {x} {y} {ren}) {major.pf})"
      return { stmt := r.stmt, pf := s!"(mpd {major'} (!! eexda {y} {r.pf}))" }

/-- Lower a case of an `∧`/`∨` elimination, `fun (h₁ : A) … => b`, with the
hypotheses' statements given. -/
partial def withHyps (minor : Expr) (ts : List M) (k : Pf → PM Pf) : PM Pf := do
  lambdaTelescope minor fun hs body => do
    unless hs.size == ts.length do throwError "elimination case: {minor}"
    withReader (fun c => { c with hyps := c.hyps ++ (hs.map (·.fvarId!)).zip ts.toArray }) do
      k (← lPf body)

partial def lPf (e : Expr) : PM Pf := do
  let e := (← instantiateMVars e).headBeta
  match e with
  | .mdata _ b => lPf b
  | .letE _ _ v b _ => lPf (b.instantiate1 v)
  | .fvar id =>
    let c ← read
    match c.hyps.findIdx? (·.1 == id) with
    | some i => return { stmt := c.hyps[i]!.2, pf := proj (c.hyps.size - 1 - i) }
    | none => throwError "unknown hypothesis {e}"
  | .lam n ty body bi =>
    if ← isV ty then
      withLocalDecl n bi ty fun x => do
        let nm ← freshP (baseName n)
        withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
          let r ← lPf (body.instantiate1 x)
          return { stmt := wal nm r.stmt, pf := s!"(!! iald {nm} {r.pf})" }
    else
      let T ← lP ty
      withLocalDecl n bi ty fun h => do
        withReader (fun c => { c with hyps := c.hyps.push (h.fvarId!, T) }) do
          let r ← lPf (body.instantiate1 h)
          -- `fun h => (… : False)` proves a negation
          if r.stmt == wfal then
            return { stmt := wn T, pf := s!"(sylib imfal (exp {r.pf}))" }
          return { stmt := wi T r.stmt, pf := s!"(exp {r.pf})" }
  | .proj ``And i h =>
    let ph ← lPf h
    let .app "an" [a, b] := ph.stmt | throwError "projection of {ph.stmt}"
    return if i == 0 then { stmt := a, pf := s!"(syl anl {ph.pf})" }
      else { stmt := b, pf := s!"(syl anr {ph.pf})" }
  | .proj ``Iff i h =>
    let ph ← lPf h
    let .app "iff" [a, b] := ph.stmt | throwError "projection of {ph.stmt}"
    return if i == 0 then { stmt := wi a b, pf := s!"(syl bi1 {ph.pf})" }
      else { stmt := wi b a, pf := s!"(syl bi2 {ph.pf})" }
  | _ =>
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const c _ => lConst c args e
  | _ => applyArgs (← lPf fn) args.toList

/-- A constant applied to arguments. -/
partial def lConst (c : Name) (args : Array Expr) (e : Expr) : PM Pf := do
  -- over-applied eliminators (the motive is a function type): split at the arity
  let arity : Option Nat := match c with
    | ``Eq.ndrec | ``Eq.rec | ``Or.casesOn | ``Or.elim | ``Exists.casesOn | ``Exists.elim
    | ``And.casesOn | ``Eq.mpr | ``Eq.mp | ``False.elim | ``absurd | ``id | ``Iff.mp | ``Iff.mpr
    | ``Classical.choose_spec => some (match c with
      | ``Eq.ndrec | ``Eq.rec | ``Or.casesOn | ``Or.elim => 6
      | ``Exists.casesOn | ``Exists.elim | ``And.casesOn => 5
      | ``Eq.mpr | ``Eq.mp | ``absurd | ``Iff.mp | ``Iff.mpr => 4
      | ``Classical.choose_spec => 3
      | _ => 2)
    | _ => none
  -- under-applied introduction rules (used as functions): eta-expand
  let fullArity : Option Nat := match c with
    | ``Or.inl | ``Or.inr => some 3 | ``And.intro | ``Iff.intro | ``Exists.intro => some 4
    | ``id => some 2 | _ => none
  if let some n := fullArity then
    if args.size < n then return ← lPf (← etaExpand e)
  match arity with
  | some n =>
    if args.size > n then
      let e' := mkAppN e.getAppFn (args.extract 0 n)
      let p ← try lConst' c (args.extract 0 n) e' catch ex => throwError "{c}: {ex.toMessageData}"
      return ← applyArgs p (args.extract n args.size).toList
  | none => pure ()
  try lConst' c args e catch ex => throwError "{c}: {ex.toMessageData}"

partial def lConst' (c : Name) (args : Array Expr) (e : Expr) : PM Pf := do
  let a (i : Nat) := args[i]!
  match c, args.size with
  | ``Exists.intro, 4 =>
    let P ← lP (← inferType e)
    let .app "ex" [.var x, Q] := P | throwError "Exists.intro: {P}"
    let ph ← lPf (a 3)
    let C ← lC (a 2)
    let ph ← coerce ph (Q.subst x C)
    match C with
    | .app "cv" [.var _] =>
      let ex ← eqv [(x, C, "cveq")] Q (Q.subst x C)
      return { stmt := P, pf := s!"(syl (!! iexe {x} {ex}) {ph.pf})" }
    | _ =>
      let w ← freshP "w"
      let ew ← eqv [(x, cv w, "cveq")] Q (Q.subst x (cv w))
      let e2 ← eqv [(w, C, "id")] (Q.subst x (cv w)) (Q.subst x C)
      let step := s!"(syl (!! iexe {x} {ew}) (mpbird (anwr {e2}) (anwl {ph.pf})))"
      return { stmt := P, pf := s!"(mpi {← issetPf C w} (!! eexda {w} {step}))" }
  | ``Exists.casesOn, 5 => existsElim (← lPf (a 3)) (a 4)
  | ``Exists.elim, 5 => existsElim (← lPf (a 3)) (a 4)
  | ``And.intro, 4 =>
    let p ← lPf (a 2); let q ← lPf (a 3)
    return { stmt := wa p.stmt q.stmt, pf := s!"(iand {p.pf} {q.pf})" }
  | ``And.left, 3 =>
    let p ← lPf (a 2)
    let .app "an" [x, _] := p.stmt | throwError "And.left"
    return { stmt := x, pf := s!"(syl anl {p.pf})" }
  | ``And.right, 3 =>
    let p ← lPf (a 2)
    let .app "an" [_, y] := p.stmt | throwError "And.right"
    return { stmt := y, pf := s!"(syl anr {p.pf})" }
  | ``And.casesOn, 5 =>
    let p ← lPf (a 3)
    let .app "an" [x, y] := p.stmt | throwError "And.casesOn of {p.stmt}"
    withHyps (a 4) [x, y] fun r =>
      return { stmt := r.stmt, pf := s!"(mpd {p.pf} (impd (exp (exp {r.pf}))))" }
  | ``Or.inl, 3 =>
    let p ← lPf (a 2); let B ← lP (a 1)
    return { stmt := wo p.stmt B, pf := s!"(syl orl {p.pf})" }
  | ``Or.inr, 3 =>
    let p ← lPf (a 2); let A ← lP (a 0)
    return { stmt := wo A p.stmt, pf := s!"(syl orr {p.pf})" }
  | ``Or.casesOn, 6 =>
    let p ← lPf (a 3)
    let .app "or" [x, y] := p.stmt | throwError "Or.casesOn of {p.stmt}"
    let r1 ← withHyps (a 4) [x] pure
    let r2 ← withHyps (a 5) [y] pure
    let r2 ← coerce r2 r1.stmt
    return { stmt := r1.stmt, pf := s!"(mpd {p.pf} (eord (exp {r1.pf}) (exp {r2.pf})))" }
  | ``Or.elim, 6 =>
    let p ← lPf (a 3)
    let C ← lP (a 2)
    let f ← lPf (a 4); let g ← lPf (a 5)
    let f ← coerce f (wi (← lP (a 0)) C); let g ← coerce g (wi (← lP (a 1)) C)
    return { stmt := C, pf := s!"(mpd {p.pf} (eord {f.pf} {g.pf}))" }
  | ``Iff.intro, 4 =>
    let p ← lPf (a 2); let q ← lPf (a 3)
    let .app "im" [x, y] := p.stmt | throwError "Iff.intro"
    let q ← coerce q (wi y x)
    return { stmt := wb x y, pf := s!"(sylc bi3 {p.pf} {q.pf})" }
  | ``Iff.mp, 4 =>
    let p ← lPf (a 2)
    let .app "iff" [x, y] := p.stmt | throwError "Iff.mp of {p.stmt}"
    let q ← coerce (← lPf (a 3)) x
    return { stmt := y, pf := s!"(mpbid {p.pf} {q.pf})" }
  | ``Iff.mpr, 4 =>
    let p ← lPf (a 2)
    let .app "iff" [x, y] := p.stmt | throwError "Iff.mpr of {p.stmt}"
    let q ← coerce (← lPf (a 3)) y
    return { stmt := x, pf := s!"(mpbird {p.pf} {q.pf})" }
  | ``False.elim, 2 =>
    let p ← lPf (a 1); let C ← lP (a 0)
    return { stmt := C, pf := s!"(syl efal {(← coerce p wfal).pf})" }
  | ``absurd, 4 =>
    let p ← lPf (a 2); let q ← lPf (a 3); let C ← lP (a 1)
    let q ← coerce q (wn p.stmt)
    return { stmt := C, pf := s!"(sylc absurd {q.pf} {p.pf})" }
  | ``id, 2 => lPf (a 1)
  | ``rfl, 2 | ``Eq.refl, 2 =>
    if ← isV (a 0) then let C ← lC (a 1); return { stmt := wceq C C, pf := "eqsidd" }
    let P ← lP (a 1); return { stmt := wb P P, pf := "biidd" }
  | ``Ne.symm, 4 =>
    let p ← lPf (a 3)
    let .app "not" [.app "eqs" [x, y]] := p.stmt | throwError "Ne.symm of {p.stmt}"
    return { stmt := wn (wceq y x), pf := s!"(mpbid (a1i (noteqi eqscomb)) {p.pf})" }
  | ``Eq.symm, 4 =>
    let p ← lPf (a 3)
    match p.stmt with
    | .app "eqs" [x, y] => return { stmt := wceq y x, pf := s!"(eqscomd {p.pf})" }
    | .app "iff" [x, y] => return { stmt := wb y x, pf := s!"(bicomd {p.pf})" }
    | s => throwError "Eq.symm of {s}"
  | ``propext, 3 => lPf (a 2)
  -- conditionals: case split on the condition (`dite` in a proof, from `split`)
  | ``dite, 5 | ``ite, 5 =>
    unless ← Meta.isProp (a 0) do throwError "{c} at a non-propositional type in a proof"
    let P ← lP (a 0)
    let t ← lPf (a 3); let f ← lPf (a 4)
    let C ← lP (a 1)
    let t ← coerce t (wi C P); let f ← coerce f (wi (wn C) P)
    return { stmt := P, pf := s!"(mpi em (eord {t.pf} {f.pf}))" }
  -- the equation lemmas of `if` on `V`
  | ``ite_eq_left, 6 | ``if_pos, 6 | ``dite_eq_left, 6 | ``dif_pos, 6
  | ``ite_eq_right, 6 | ``if_neg, 6 | ``dite_eq_right, 6 | ``dif_neg, 6 =>
    let pos := c == ``ite_eq_left || c == ``if_pos || c == ``dite_eq_left || c == ``dif_pos
    let hc ← lPf (a 2)
    let S ← lP (← inferType e)
    let .app "eqs" [L, R] := S | throwError "{c}: {S}"
    let .app "ifc" [C, _, _] := L | throwError "{c}: {L}"
    let hc ← coerce hc (if pos then C else wn C)
    let _ := R
    return { stmt := S, pf := s!"(syl {if pos then "ifpos" else "ifneg"} {hc.pf})" }
  | ``ite_eq_left_of_eq_true, 6 =>
    let h ← lPf (a 5)
    let S ← lP (← inferType e)
    return { stmt := S, pf := s!"(syl ifpos (mpbird {h.pf} (a1i itru)))" }
  | ``eq_true, 2 =>
    let h ← lPf (a 1)
    return { stmt := wb h.stmt wtru, pf := s!"(sylc bi3 (a1i (a1i itru)) (syl ax_1 {h.pf}))" }
  | ``of_eq_true, 2 =>
    let h ← lPf (a 1)
    let .app "iff" [P, _] := h.stmt | throwError "of_eq_true of {h.stmt}"
    return { stmt := P, pf := s!"(mpbird {h.pf} (a1i itru))" }
  | ``eq_self, 2 =>
    if ← isV (a 0) then
      let A ← lC (a 1)
      return { stmt := wb (wceq A A) wtru, pf := "(a1i (ibii (a1i itru) (a1i eqsid)))" }
    let P ← lP (a 1)
    return { stmt := wb (wb P P) wtru, pf := "(a1i (ibii (a1i itru) (a1i biid)))" }
  | ``congrFun', 6 | ``congrFun, 6 =>
    -- `congrFun' (congrArg f h) b` is `congrArg (fun x => f x b) h` (`f x` may
    -- be a function of propositions, which do not quantify)
    if (a 4).isAppOfArity ``congrArg 6 then
      let ca := (a 4).getAppArgs
      let f' := Expr.lam `x ca[0]! (mkApp (mkApp (ca[4]!.liftLooseBVars 0 1) (.bvar 0))
        ((a 5).liftLooseBVars 0 1)) .default
      return ← lConst' ``congrArg #[ca[0]!, ca[1]!, ca[2]!, ca[3]!, f', ca[5]!] e
    -- `h : f = g` is pointwise (`A. x f x == g x`); instantiate it at `a`
    let h ← lPf (a 4)
    applyArgs h [a 5]
  | ``Classical.em, 1 =>
    let P ← lP (a 0)
    return { stmt := wo P (wn P), pf := "(a1i em)" }
  | ``congr, 8 =>
    -- `f₁ a₁ = f₂ a₂` from `f₁ = f₂` (pointwise) and `a₁ = a₂`
    let h1 ← applyArgs (← lPf (a 6)) [a 4]
    let h2 ← lPf (a 7)
    let .app "eqs" [S, T] := h2.stmt | throwError "congr of {h2.stmt}"
    let G1 ← lC (mkApp (a 3) (a 4))
    let G2 ← lC (mkApp (a 3) (a 5))
    let G1' := match h1.stmt with | .app "eqs" [_, r] => r | _ => G1
    let e ← eqvCong S T h2.pf G1' G2
    let .app "eqs" [L, _] := h1.stmt | throwError "congr: {h1.stmt}"
    return { stmt := wceq L G2, pf := s!"(eqstrd {h1.pf} {e})" }
  | ``id, 1 =>
    let P ← lP (a 0)
    return { stmt := wi P P, pf := "(a1i id)" }
  | ``Eq.trans, 6 =>
    let p ← lPf (a 4); let q ← lPf (a 5)
    match p.stmt, q.stmt with
    | .app "eqs" [x, _], .app "eqs" [_, z] => return { stmt := wceq x z, pf := s!"(eqstrd {p.pf} {q.pf})" }
    | .app "iff" [x, _], .app "iff" [_, z] => return { stmt := wb x z, pf := s!"(bitrd {p.pf} {q.pf})" }
    | s, _ => throwError "Eq.trans of {s}"
  | ``Classical.choose_spec, 3 =>
    -- `choose_spec (h : ∃ x, p x) : p (choose h)`, by `gchab` at a set `y`
    -- equal to `gch {x | p}`
    let hp ← lPf (a 2)
    let .app "ex" [.var x, P] := hp.stmt | throwError "choose_spec of {hp.stmt}"
    -- a copy of `P` with its own bound variables, to substitute into `P`
    let P' ← (M.freshen (fun b => modifyGet fun n => (s!"{b.takeWhile Char.isAlpha}{n}", n + 1)) P : StateRefT Nat MetaM M)
    let E : M := .app "gch" [.app "ab" [.var x, P']]
    let y ← freshP "w"
    -- and the statement gets a third copy, so no binder of the rewrite occurs
    -- in the context
    let P1 ← (M.freshen (fun b => modifyGet fun n => (s!"{b.takeWhile Char.isAlpha}{n}", n + 1)) P : StateRefT Nat MetaM M)
    let Py := P1.subst x (cv y)
    let sb ← eqv [(x, cv y, "cveq")] P Py
    -- the context says `cv y == gch {x | P}`; `E` is its renamed copy
    let E0 : M := .app "gch" [.app "ab" [.var x, P]]
    let toE := s!"(eqstrd anr (a1i (trud {← eqv [] E0 E})))"
    let rw ← eqv [(y, E, toE)] Py (P1.subst x E)
    let step := s!"(mpbid {rw} (sylib (!! sbe {x} {sb}) (sylc (!! gchab {x}) (anwl {hp.pf}) anr)))"
    return { stmt := P1.subst x E, pf := s!"(mpi (!! ax_gch1 {y}) (!! eexda {y} {step}))" }
  | ``Eq.mpr, 4 | ``Eq.mp, 4 =>
    let h ← lPf (a 2)
    let .app "iff" [x, y] := h.stmt | throwError "{c} of {h.stmt}"
    if c == ``Eq.mpr then
      let b ← coerce (← lPf (a 3)) y
      return { stmt := x, pf := s!"(mpbird {h.pf} {b.pf})" }
    else
      let b ← coerce (← lPf (a 3)) x
      return { stmt := y, pf := s!"(mpbid {h.pf} {b.pf})" }
  | ``congrArg, 6 =>
    -- `congrArg (f : α → β) (h : s = t) : f s = f t`, for `α` either `V` or
    -- `Prop`: rewrite inside `f`'s body
    let h ← lPf (a 5)
    let (S, T) ← match h.stmt with
      | .app "eqs" [S, T] | .app "iff" [S, T] => pure (S, T)
      | s => throwError "congrArg of {s}"
    lambdaTelescope (← etaExpand (a 4)) fun xs body => do
      let #[x] := xs | throwError "congrArg of a non-unary function {a 4} : {← inferType (a 4)}"
      let nm ← freshP "w"
      let isSet ← isV (a 0)
      withReader (fun c => if isSet then { c with sets := (x.fvarId!, nm) :: c.sets }
          else { c with props := (x.fvarId!, nm) :: c.props }) do
        let B ← if (← inferType body).isProp then lP body else lC body
        let sub := fun r => if isSet then B.subst nm r else B.substVar nm r
        let e ← eqvCong S T h.pf (sub S) (sub T)
        let stmt := if isClass B then wceq (sub S) (sub T) else wb (sub S) (sub T)
        return { stmt, pf := e }
  | ``Eq.ndrec, 6 | ``Eq.rec, 6 =>
    -- `@Eq.ndrec V s motive m t h : motive t`
    let m ← lPf (a 3)
    let h ← lPf (a 5)
    let .app "eqs" [S, T] := h.stmt | throwError "{c} of {h.stmt}"
    lambdaTelescope (a 2) fun xs body => do
      let x := xs[0]!
      let nm ← freshP "w"
      withReader (fun c => { c with sets := (x.fvarId!, nm) :: c.sets }) do
        let B ← lP body
        let m ← coerce m (B.subst nm S)
        -- `H := cv nm == S`-free route: rewrite `B[S]` to `B[T]` under `G`
        let e ← eqvRewrite S T h.pf B nm
        return { stmt := B.subst nm T, pf := s!"(mpbid {e} {m.pf})" }
  | _, _ =>
    if c == `ConLeche.SetTheory.mem_image && args.size ≥ 3 then
      -- the bridge's schema, at the lowered body of `f`
      lambdaTelescope (← etaExpand (a 2)) fun xs body => do
        let #[x] := xs | throwError "mem_image of a non-unary function"
        let y ← freshP "y"
        withReader (fun c => { c with sets := (x.fvarId!, y) :: c.sets }) do
          let F ← lC body
          let av ← freshP "a"; let zv ← freshP "z"
          let S := wal av (wal zv (wb (wcel (cv zv) (.app "imgc" [.var y, F, cv av]))
            (wex y (wa (wcel (cv y) (cv av)) (wceq (cv zv) F)))))
          let p : Pf := { stmt := S, pf := s!"(a1i (! cl_mem_image {y} {av} {zv} $ {F} $))" }
          applyArgs p (args.extract 3 args.size).toList
    else if (`ConLeche).isPrefixOf c && !handPorted.contains c &&
        (← isGeneric (← getConstInfo c).type) then
      -- generic in a function or predicate: inline the proof (monomorphization)
      let ci ← getConstInfo c
      let some (.thmInfo t) := (← getEnv).find? c | throwError "{c}: generic, but not a theorem"
      let lvls := e.getAppFn.constLevels!
      lPf ((t.value.instantiateLevelParams ci.levelParams lvls).beta args)
    else if c.getPrefix == `ConLeche.SetTheory || (`ConLeche).isPrefixOf c then
      -- a con-leche theorem: instantiate `V` and the instance
      let V := (← read).V
      let _ := V
      let base := mkAppN (.const c (← mkFreshLevelMVars (← getConstInfo c).numLevelParams)) (args.extract 0 2)
      let ty ← inferType base
      let S ← lP ty
      let bs := (binders S).eraseDups
      let p : Pf := { stmt := S, pf := s!"(a1i (!! {mm0Name c} {" ".intercalate bs}))" }
      applyArgs p (args.extract 2 args.size).toList
    else match ← deltaExpand? e with
      -- a definition (a `match` auxiliary, …): expand it
      | some e' => lPf e'
      | none => throwError "unsupported constant {c} with {args.size} arguments"

/-- A proof of `G -> (B[S] <-> B[T])` from `hp : G -> S == T`, where `B`
mentions the variable `x` (as `cv x`). -/
partial def eqvRewrite (S T : M) (hp : String) (B : M) (x : String) : PM String := do
  -- eqv with the substitution read as `cv x == T` after instantiating `x := S`
  -- is the same as proving `B[S] <-> B[T]` by congruence from `S == T`
  eqvCong S T hp (B.subst x S) (B.subst x T)

/-- Congruence: `G -> (P <-> Q)` where `Q` is `P` with some occurrences of the
class `S` replaced by `T`, from `hp : G -> S == T`. -/
partial def eqvCong (S T : M) (hp : String) (P Q : M) : PM String := do
  if P == Q then return if isClass P then "eqsidd" else "biidd"
  if P == S && Q == T then return hp
  match P, Q with
  | .app "al" [.var x, P1], .app "al" [.var y, Q1] =>
    if x == y then return s!"(!! aleqd {x} {← eqvCong S T hp P1 Q1})"
    throwError "eqvCong: renaming under a binder"
  | .app "imgc" [.var x, F1, A1], .app "imgc" [.var y, F2, A2] =>
    if x == y then return s!"(!! imgceqd {x} {← eqvCong S T hp F1 F2} {← eqvCong S T hp A1 A2})"
    throwError "eqvCong: renaming under imgc"
  | .app "ab" [.var x, P1], .app "ab" [.var y, Q1] =>
    if x == y then return s!"(!! abeqd {x} {← eqvCong S T hp P1 Q1})"
    throwError "eqvCong: renaming under a binder"
  | .app "ex" [.var x, P1], .app "ex" [.var y, Q1] =>
    if x == y then return s!"(!! exeqd {x} {← eqvCong S T hp P1 Q1})"
    throwError "eqvCong: renaming under a binder"
  | .app f as, .app g bs =>
    if f != g || as.length != bs.length then throwError "eqvCong: {P} vs {Q}"
    match eqdFor f with
    | some l =>
      let ps ← (as.zip bs).mapM fun (a, b) => eqvCong S T hp a b
      return s!"({l} {" ".intercalate ps})"
    | none => throwError "eqvCong: no congruence lemma for {f}"
  | _, _ => throwError "eqvCong: {P} vs {Q}"
end

/-- Lower a con-leche theorem to an MM1 theorem. -/
def lowerTheorem (c : Name) : MetaM String := do
  let ci ← getConstInfo c
  let some v := (match ci with | .thmInfo t => some t.value | _ => ci.value? (allowOpaque := true)) | throwError "{c} has no proof"
  let ty := ci.type
  forallBoundedTelescope ty (some 2) fun vs body => do
    let #[V, inst] := vs | throwError "{c}: not of the form ∀ V [SetTheory V], P"
    let _ := inst
    let go : PM String := do
      let S ← lP body
      let pf ← lPf (v.beta vs)
      let pf ← coerce pf S
      let bs := (binders S).eraseDups
      let bnd := if bs.isEmpty then "" else s!" \{{" ".intercalate bs}: nat}"
      return s!"theorem {mm0Name c}{bnd}:\n  $ {S} $ =\n'(trud {pf.pf});"
    (go { V, cache := ← IO.mkRef {} }).run' 0

end Lower
