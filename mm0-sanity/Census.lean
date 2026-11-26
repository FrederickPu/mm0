import Lean.Data.Json

/-!
# Census of exported Lean declarations (Plan.md, L1)

Reads a `lean4export` file (format 3.1, one JSON object per line: names
`in`, levels `il`, expressions `ie`, then declarations) and reports what the
compiler would have to support: declaration kinds, axioms, inductive types
(mutual, nested, reflexive, indexed), universe polymorphism, expression node
kinds, literals and projections, the constants used most, and the sizes of the
largest terms (shared, and as trees).

    lake env lean --run Census.lean FILE.ndjson
-/

open Lean

structure St where
  names : Std.HashMap Nat String := {}
  exprs : Array Json := #[]           -- by expression id
  decls : Array (String × Json) := #[]

def nameOf (st : St) (i : Nat) : String := (st.names.get? i).getD s!"#{i}"

def getNat (j : Json) (k : String) : Nat := ((j.getObjValD k).getNat?.toOption).getD 0

partial def readName (names : Std.HashMap Nat String) (o : Json) : String :=
  let pre := getNat o "pre"
  let p := if pre == 0 then "" else (names.get? pre).getD s!"#{pre}" ++ "."
  match o.getObjVal? "str" with
  | .ok (.str s) => p ++ s
  | _ => p ++ toString (getNat o "num")

/-- The kind of an expression node and its children. -/
def exprKind (j : Json) : String × List Nat :=
  let ks := ["app", "lam", "forallE", "letE", "const", "bvar", "sort", "lit", "proj", "mdata",
    "fvar", "mvar"]
  match ks.find? fun k => (j.getObjVal? k).isOk with
  | some "app" => let o := j.getObjValD "app"; ("app", [getNat o "fn", getNat o "arg"])
  | some "lam" => let o := j.getObjValD "lam"; ("lam", [getNat o "type", getNat o "body"])
  | some "forallE" => let o := j.getObjValD "forallE"; ("forallE", [getNat o "type", getNat o "body"])
  | some "letE" => let o := j.getObjValD "letE";
      ("letE", [getNat o "type", getNat o "value", getNat o "body"])
  | some "proj" => let o := j.getObjValD "proj"; ("proj", [getNat o "struct"])
  | some "mdata" => let o := j.getObjValD "mdata"; ("mdata", [getNat o "expr"])
  | some "lit" =>
    match (j.getObjValD "lit").getObjVal? "natVal" with
    | .ok _ => ("lit.nat", [])
    | _ => ("lit.str", [])
  | some k => (k, [])
  | none => ("?", [])

def bump (m : Std.HashMap String Nat) (k : String) (n : Nat := 1) : Std.HashMap String Nat :=
  m.insert k ((m.get? k).getD 0 + n)

def top (m : Std.HashMap String Nat) (n : Nat) : List (String × Nat) :=
  (m.toList.toArray.qsort (fun a b => a.2 > b.2)).toList.take n

def main (args : List String) : IO Unit := do
  let some file := args.head? | IO.eprintln "usage: Census FILE.ndjson"
  let lines ← IO.FS.lines file
  let mut st : St := {}
  let mut exprs : Std.HashMap Nat Json := {}
  for line in lines do
    let .ok j := Json.parse line | continue
    if let .ok n := j.getObjValAs? Nat "in" then
      let o := match j.getObjVal? "str" with | .ok o => o | _ => j.getObjValD "num"
      st := { st with names := st.names.insert n (readName st.names o) }
    else if let .ok n := j.getObjValAs? Nat "ie" then
      exprs := exprs.insert n j
    else if (j.getObjVal? "il").isOk || (j.getObjVal? "meta").isOk then
      pure ()
    else
      for k in ["thm", "def", "axiom", "opaque", "quot", "inductive"] do
        if let .ok o := j.getObjVal? k then st := { st with decls := st.decls.push (k, o) }
  -- expression node kinds and constant references (over the shared DAG)
  let mut kinds : Std.HashMap String Nat := {}
  let mut consts : Std.HashMap String Nat := {}
  for (_, j) in exprs.toList do
    let (k, _) := exprKind j
    kinds := bump kinds k
    if k == "const" then
      consts := bump consts (nameOf st (getNat (j.getObjValD "const") "name"))
  -- tree sizes, memoized over the DAG
  let ids := (exprs.toList.map (·.1)).toArray.qsort (· < ·)
  let mut tree : Std.HashMap Nat Nat := {}
  for i in ids do
    let (_, cs) := exprKind (exprs.get! i)
    tree := tree.insert i (1 + cs.foldl (fun s c => s + (tree.get? c).getD 1) 0)
  -- declarations
  let mut dk : Std.HashMap String Nat := {}
  let mut poly := 0
  let mut core := 0
  let mut frag := 0
  let mut axioms := #[]
  let mut big : Array (String × Nat) := #[]
  let mut inds := #[]
  let mut indStats : Std.HashMap String Nat := {}
  for (k, o) in st.decls do
    dk := bump dk k
    if k == "inductive" then
      for t in (o.getObjValD "types").getArr?.toOption.getD #[] do
        let nm := nameOf st (getNat t "name")
        let all := ((t.getObjValD "all").getArr?.toOption.getD #[]).size
        let nested := getNat t "numNested"
        let idx := getNat t "numIndices"
        let isRec := (t.getObjValD "isRec") == .bool true
        let refl := (t.getObjValD "isReflexive") == .bool true
        let lps := ((t.getObjValD "levelParams").getArr?.toOption.getD #[]).size
        indStats := bump indStats "types"
        if all > 1 then indStats := bump indStats "mutual"
        if nested > 0 then indStats := bump indStats "nested"
        if refl then indStats := bump indStats "reflexive"
        if isRec then indStats := bump indStats "recursive"
        if idx > 0 then indStats := bump indStats "indexed"
        if lps > 0 then indStats := bump indStats "universe-polymorphic"
        let flags := (if all > 1 then [s!"mutual({all})"] else []) ++
          (if nested > 0 then [s!"nested({nested})"] else []) ++
          (if refl then ["reflexive"] else []) ++ (if idx > 0 then [s!"indices={idx}"] else [])
        inds := inds.push s!"{nm} {flags}"
      continue
    let nm := nameOf st (getNat o "name")
    if k == "axiom" then axioms := axioms.push nm
    if ((o.getObjValD "levelParams").getArr?.toOption.getD #[]).size > 0 then poly := poly + 1
    if nm.startsWith "Fragment." then frag := frag + 1 else core := core + 1
    if let .ok v := o.getObjValAs? Nat "value" then
      big := big.push (nm, (tree.get? v).getD 0)
  IO.println s!"== {file}"
  IO.println s!"declarations: {top dk 10}"
  IO.println s!"  in Fragment.*: {frag}, elsewhere (Lean core etc.): {core}"
  IO.println s!"  universe-polymorphic (non-inductive): {poly}"
  IO.println s!"axioms: {axioms.toList}"
  IO.println s!"inductive types: {top indStats 10}"
  IO.println s!"expression nodes (shared): {exprs.size}"
  IO.println s!"  by kind: {top kinds 20}"
  IO.println s!"most referenced constants (by distinct nodes): {top consts 40}"
  let watch := ["WellFounded.fix", "WellFounded.fixF", "Acc.rec", "Decidable.decide", "of_decide_eq_true",
    "Nat.decEq", "Classical.choice", "propext", "Quot.sound", "Quot.lift", "Quot.mk", "Eq.mpr",
    "of_eq_true", "Lean.Omega.LinearCombo", "Nat.ble", "Nat.add", "Nat.mul", "Nat.sub", "Nat.div",
    "Nat.mod", "Nat.beq", "String", "Char", "UInt64", "Array", "HashMap", "OfNat.ofNat",
    "instOfNatNat", "Lean.Name"]
  IO.println "watched constants:"
  for w in watch do
    let n := consts.toList.foldl (fun s (c, k) => if c == w || c.startsWith (w ++ ".") then s + k else s) 0
    IO.println s!"  {w}: {n}"
  let bigs := (big.qsort (fun a b => a.2 > b.2)).toList.take 15
  IO.println s!"largest values as trees (nodes): {bigs}"
  let total := big.foldl (fun s (_, n) => s + n) 0
  IO.println s!"total tree size of all values: {total}"
  IO.println s!"inductives:"
  for i in inds do IO.println s!"  {i}"
