import Lean

/-!
# The lowering compiler: MM0 expressions and Lean statements

The compiler (Plan.md, L3) turns con-leche's Lean theorems into MM1 theorems
over `settheory/bridge.mm1`, whose `.mmb` the verified checker checks against
`tg.mm0`. It is untrusted: what it emits is checked.

This file has the MM0 side (expressions, printed fully parenthesized in prefix
form, so no notation is involved) and the lowering of Lean propositions and
`V`-valued terms:

* a Lean variable `x : V` is the set variable `x`, used as the class `cv x`;
* `V`-valued terms are classes: `SetTheory`'s operations are the bridge's
  `upc`/`unc`/`pwc`/`imgc`, con-leche's own definitions lower to MM0
  definitions of the same shape;
* `Mem s t` is `wcel S T`, `@Eq V s t` is `wceq S T`;
* the connectives and quantifiers (over `V`) are MM0's.

Bound variables get globally fresh names, so no MM0 distinct-variable
condition is ever violated by a name clash.
-/

namespace Compiler

open Lean

/-- A head beta pass may expose another lambda-headed application. Normalize
the head completely before dispatching on source expression structure. -/
partial def headBetaNF (e : Expr) : Expr :=
  let next := e.headBeta
  if next == e then e else headBetaNF next

/-- An MM0 expression: a variable or a term applied to arguments. -/
inductive M where
  | var (n : String)
  | app (f : String) (args : List M)
  deriving BEq, Inhabited, Repr

partial def M.toString : M → String
  | .var n => n
  | .app f [] => f
  | .app f as => "(" ++ " ".intercalate (f :: as.map M.toString) ++ ")"

instance : ToString M := ⟨M.toString⟩

/-- The names of the variables occurring in an expression. -/
partial def M.vars : M → List String
  | .var n => [n]
  | .app _ as => as.foldl (fun acc a => acc ++ a.vars) []

-- The term names are `settheory/zfbase.mm1`'s (peano's): `im` is `tg.mm0`'s
-- `wi`, and so on.
def wi (a b : M) : M := .app "im" [a, b]
def wn (a : M) : M := .app "not" [a]
def wa (a b : M) : M := .app "an" [a, b]
def wo (a b : M) : M := .app "or" [a, b]
def wb (a b : M) : M := .app "iff" [a, b]
def wal (x : String) (a : M) : M := .app "al" [.var x, a]
def wex (x : String) (a : M) : M := .app "ex" [.var x, a]
def cv (x : String) : M := .app "cv" [.var x]
def wcel (a b : M) : M := .app "wcel" [a, b]
def wceq (a b : M) : M := .app "eqs" [a, b]
def wtru : M := .app "tru" []
def wfal : M := wn wtru

/-- What a Lean binder stands for. -/
inductive Kind where
  /-- the universe type `V` -/
  | univ
  /-- the `SetTheory V` instance -/
  | inst
  /-- a set (a variable of type `V`) -/
  | set
  /-- a proposition variable, or a hypothesis (a proof of one) -/
  | prop
  | hyp
  deriving BEq, Repr, Inhabited

/-- The lowering state: the names given to the loose bound variables (innermost
first), and a counter for fresh names. -/
structure Ctx where
  names : List (String × Kind) := []
  deriving Inhabited

abbrev LowerM := StateT Nat (Except String)

def fresh (base : String := "v") : LowerM String := do
  let n ← get; set (n + 1); return s!"{base}{n}"

/-- A short alphabetic stem of a Lean binder name, for readable fresh names. -/
def baseName (n : Name) : String :=
  let s := String.ofList ((n.toString.toList.takeWhile Char.isAlpha).take 3)
  if s.isEmpty then "v" else s

/-- How `SetTheory`'s operations and con-leche's definitions lower: a Lean
constant and the MM0 term it becomes (applied to the lowered explicit
arguments, after `V` and the instance). -/
def opTable : List (Name × String) :=
  [(`ConLeche.SetTheory.upair, "upc"), (`ConLeche.SetTheory.sUnion, "unc"),
   (`ConLeche.SetTheory.power, "pwc")]

def setTheoryPrefix : Name := `ConLeche.SetTheory

/-- The arguments of `@c V inst a₁ … aₙ` after `V` and the instance. -/
def dropUnivInst (args : Array Expr) : Array Expr := args.extract 2 args.size

mutual
/-- Lower a proposition. -/
partial def lowerProp (cx : Ctx) (e : Expr) : LowerM M := do
  let e := e.headBeta
  match e with
  | .forallE n ty body _ =>
    match ← classify cx ty with
    | .set =>
      let x ← fresh (baseName n)
      return wal x (← lowerProp { names := (x, .set) :: cx.names } body)
    | .hyp | .prop =>
      if body.hasLooseBVar 0 then throw s!"dependent implication: {e}"
      return wi (← lowerProp cx ty) (← lowerProp { names := ("_", .hyp) :: cx.names } body)
    | k => throw s!"unsupported binder kind {repr k} in proposition"
  | _ =>
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn, args.size with
  | .const ``True _, 0 => return wtru
  | .const ``False _, 0 => return wfal
  | .const ``Not _, 1 => return wn (← lowerProp cx args[0]!)
  | .const ``And _, 2 => return wa (← lowerProp cx args[0]!) (← lowerProp cx args[1]!)
  | .const ``Or _, 2 => return wo (← lowerProp cx args[0]!) (← lowerProp cx args[1]!)
  | .const ``Iff _, 2 => return wb (← lowerProp cx args[0]!) (← lowerProp cx args[1]!)
  | .const ``Eq _, 3 => return wceq (← lowerSet cx args[1]!) (← lowerSet cx args[2]!)
  | .const ``Ne _, 3 => return wn (wceq (← lowerSet cx args[1]!) (← lowerSet cx args[2]!))
  | .const ``Exists _, 2 =>
    match args[1]! with
    | .lam n _ body _ =>
      let x ← fresh (baseName n)
      return wex x (← lowerProp { names := (x, .set) :: cx.names } body)
    | _ => throw s!"Exists of a non-lambda: {e}"
  | .const `ConLeche.SetTheory.Mem _, 4 =>
    return wcel (← lowerSet cx args[2]!) (← lowerSet cx args[3]!)
  | .const `ConLeche.IsTGUniverse _, 3 =>
    match ← lowerSet cx args[2]! with
    | .app "cv" [.var u] => return .app "wtgu" [.var u]
    | _ => throw s!"IsTGUniverse of a compound class"
  | .bvar i, 0 =>
    match cx.names[i]? with
    | some (x, .prop) => return .var x
    | _ => throw s!"bound variable #{i} is not a proposition"
  | _, _ => throw s!"unsupported proposition: {e}"

/-- Lower a term of type `V` to a class. -/
partial def lowerSet (cx : Ctx) (e : Expr) : LowerM M := do
  let e := e.headBeta
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .bvar i =>
    if args.size != 0 then throw s!"applied bound variable: {e}"
    match cx.names[i]? with
    | some (x, .set) => return cv x
    | _ => throw s!"bound variable #{i} is not a set"
  | .const c _ =>
    match opTable.lookup c with
    | some t => return .app t (← (dropUnivInst args).toList.mapM (lowerSet cx))
    | none => throw s!"unsupported set constant {c}"
  | _ => throw s!"unsupported set term: {e}"

/-- What the type `ty` of a binder makes the bound variable. -/
partial def classify (cx : Ctx) (ty : Expr) : LowerM Kind := do
  match ty with
  | .sort .zero => return .prop
  | .sort _ => return .univ
  | .app (.const `ConLeche.SetTheory _) _ => return .inst
  | .bvar i =>
    match cx.names[i]? with
    | some (_, .univ) => return .set
    | _ => return .hyp
  | _ => return .hyp
end

/-- Lower a theorem statement `∀ {V} [inst] …, P`: `V` and the instance are
the ambient universe and the bridge's operations. -/
def lowerStatement (ty : Expr) : LowerM M := do
  match ty with
  | .forallE _ (.sort _) (.forallE _ (.app (.const `ConLeche.SetTheory _) (.bvar 0)) body _) _ =>
    lowerProp { names := [("_inst", .inst), ("_V", .univ)] } body
  | _ => throw "not of the form ∀ {V} [SetTheory V], P"

end Compiler
