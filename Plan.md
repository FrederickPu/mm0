# Plan: con-leche's main theorem, lowered to set theory in MM0

## Goal

Prove the main statement already proved by the pinned con-leche project
(https://github.com/leanprover/con-leche), in Metamath Zero (MM0),
as a theorem of **first-order set theory**: set.mm's ZFC plus Grothendieck universes, nothing
else. The theorem is con-leche's own main theorem, with con-leche's own Lean proof, lowered to
set.mm proofs by a compiler.

The concrete final source target is **`ConLeche.main_no_False`**, the statement highlighted
in the pinned upstream README, from `ConLeche/MainTheorem.lean` (lines 55–58 at revision
`bc6676101c488e21ce71a317b33905534d497e14`). Given `V` and its `SetTheory` instance, a
modeled successful run on a file, that file's bytes in the filesystem snapshot, and the
syntactic predicate `jsonWithTheoremFalse` on those bytes, it derives `False`: such a file
cannot be accepted. Preserve the source statement's hypotheses, quantifiers, and conclusion.
The stronger model-existence result used by its proof is supporting material, not a reason
to replace the final goal by a stronger soundness theorem of our choosing.

```
con-leche (Lean definitions + Lean proofs)
   │ definitions ──(lowered or written, manually vetted)──> con-leche/main_no_False.mm0
   │ proofs ───────(compiled, untrusted)────────────────> con-leche/main_no_False.mmb
   ▼
MM0 checks the .mmb against the .mm0, over set.mm's axioms
```

Trusted: set.mm's axioms (plus `ax-groth`), the manually reviewed statement layer, and an MM0
verifier (mm0-c, or the verified checker in `mm0-lean4/MM0/Check.lean`). Untrusted: the compiler.
MM0 rejects invalid proofs. A valid proof of a mistranslated statement is a separate risk:
definition and statement fidelity must connect the emitted objects to con-leche's semantics.

## Architecture

1. **Set theory.** set.mm's ZFC with `ax-groth` (Tarski–Grothendieck), which gives con-leche's
   ω-chain of universes. con-leche's own axiomatic core (`ConLeche/SetTheory/Core.lean`) is ZF⁻
   plus that chain, and derives choice and infinity.
2. **The semantic library.** con-leche's set-theoretic operators and their laws as MM0
   definitions and theorems over set.mm: the counterpart of `ConLeche/SetTheory/Derive/*` and
   the Fragment's `SetLib` (`pt`, truth values, graphs, `piSet`, `app`, `univ`, `typeU`,
   `piV`/`lamV`, least fixpoints). This is what Lean's types and terms are interpreted into.
3. **The statement layer** (the trusted `.mm0`). con-leche's main theorem stated over set theory:
   Lean's data (`Name`, `Level`, `Expr`, `Decl`, …) as sets, the checker's relation (`Checks`),
   and the conclusion (no accepted list of declarations proves `False`). Lowering may produce
   the first draft, but the target is cleaned up, made human-readable, and manually vetted.
4. **The compiler** (untrusted). Reads Lean kernel declarations (exported with `lean4export`,
   which ships with the toolchain) and emits, for each declaration, its set-theoretic
   interpretation as an MM0 definition and a set.mm proof that the value's interpretation is a
   member of the type's. Definitional equality becomes set equalities; inductive types become
   least fixpoints, with their recursors and ι-rules; `propext`, `Quot` and `Classical.choice`
   become set.mm theorems.
5. **Closing the loop.** Run the compiler on con-leche (and the Lean core declarations it
   uses). This gives a set.mm proof of the interpretation of con-leche's main theorem. Then prove
   in MM0 that this interpretation is the hand-written statement of step 3.

The local package is `con-leche/` (Lake package `mm0-con-leche`), with library targets
`Semantic` and `Compiler`; the executable remains `lower`, rooted at `Compiler.Main`.
The upstream dependency remains `con-leche`, pinned to its source revision. Mathematical
semantic specifications/proofs and source/body fidelity checks live only in `Semantic`.
`Compiler` performs actual lowering; metadata may reference shared source constructor
definitions, but semantic sanity checks run independently. The lowerer neither invokes the
recursion semantic checker at bootstrap nor performs source-model correspondence audits while emitting.

### Fixed human-reviewed target and untrusted proof search

The final acceptance target is **`con-leche/main_no_False.mm0`**, containing the definitions,
foundational assumptions, and the exact translated `ConLeche.main_no_False` statement. A human must be
able to read that file and understand what is being proved without consulting the compiler
or the original Lean declarations to discover its meaning. Initial generation through
lowering is allowed; opaque generated identifiers and hidden interpretation choices must
be resolved during manual review before the target is frozen.
The filename names the source theorem directly; the pinned source statement determines
what must be proved.

`Semantic` develops and checks the set-theoretic interpretation underlying that target.
A Lean model of MM0 alone establishes a soundness direction, not that every required
con-leche result is derivable in MM0. The relevant definitions and interpretation laws
also need actual MM0 proofs, culminating in the main theorem prescribed by the target.

After the target and interface are settled, the definitive gate is MM0 verification of
`con-leche/main_no_False.mmb` against **that fixed `con-leche/main_no_False.mm0`**. The goal is hard-coded
in the target file itself; there is no independent source-goal manifest or separate
statement-matching mechanism. Compiler changes and unsupervised agent proof-search or
optimization may change how the proof is obtained, never what the fixed target requires.
Changes to the reviewed target need human review; compiler changes do not affect soundness
when their proof file verifies against it.

This is the intended end-state, not the current completion status. `tg.mm0` and the existing
lowering/semantic boundary gates are development groundwork. The complete human-reviewed
`con-leche/main_no_False.mm0` and its proof are not yet present. Completing that semantic foundation
takes priority over treating source-coverage improvements as a proof of the final main statement.

### Binding rule: use con-leche's deep embedding throughout

All lowering of Lean types, terms, definitions, constructor applications and recursors must
use **only the exact deep set-theoretic embedding of the pinned con-leche revision**.
Its semantics are the specification
of the lowering, not merely inspiration for a similar model. Port its definitions and laws
(`SetTheory`, `SetModel`, `Semantics`, and the Fragment counterpart for the first target) to
MM0 and prove the correspondence. The result remains first-order set theory; no HOL layer or
new per-datatype axioms are introduced.

- **Types and values.** Types denote the sets prescribed by con-leche; terms denote their
  represented members. Preserve con-leche's universe, truth-value and proof-irrelevant `pt`
  regimes. Do not replace a source type by a more convenient MM0 sort or proposition. The
  direct logical view of Prop below must be connected to, rather than replace, its deep view.
- **Functions and application.** Use con-leche's `piV`/`lamV`/`app` semantics, including their
  regime conditions. In the graph regime a function is a set of ordered pairs. Its domain is
  recoverable from the graph, and typing proves exact domain, totality, single-valuedness and
  membership in the dependent result fibre. `app` applies that represented function; it does
  not dispatch on a datatype or constructor tag. Preserve the source's off-domain behaviour
  wherever it is observable, and its `pt` behaviour in the proposition regime.
- **Constructors.** Obtain tags, payload layout, parameter treatment and index computation
  from con-leche's actual inductive semantics. A specification supplies a dependent field
  telescope: later field domains and the resulting index may depend on earlier arguments.
  In the data regime constructor values are tagged tuples; a constructor awaiting arguments
  is represented by the corresponding curried abstractions/graphs. Constructor application
  uses the ordinary application semantics. Saturated applications may assemble a value
  directly only through a checked equality to that application.
- **Tags are not a new encoding choice.** The earlier `node(tag, tuple(fields))` examples
  are schematic, not permission to substitute an arbitrary pair or numbering convention.
  For example, the pinned Fragment's `IndCommon.lean` uses `S.tagOf j = S.nKS + j`, reverses
  its stored field list in `ctorVal`, and returns `pt` in the proposition regime. Preserve
  these details, including nested/mutual-block conventions, rather than assuming every
  constructor tag is its global environment index or always starts at zero locally.
- **Inductives, uniformly.** Lower a declaration to specification data, establish validity
  and universe bounds, then instantiate the generic least-fixpoint, constructor,
  induction/recursion and computation theorems corresponding to con-leche's `IndSpec` /
  `IndSem` / `IndRec` route for ordinary inductive declarations, including Bool, lists,
  indexed families, structures and mutual blocks. Preserve explicitly designated source
  built-ins rather than replacing them with a different uniform encoding: the pinned
  `ConLeche/SetModel/Value.lean`, for example, interprets built-in Nat using `omega`,
  `natSuccV` and `natRecV`. These source-specified constants need the same correspondence
  checks, not a new invented implementation keyed by a Lean name. Respect proof irrelevance
  and the allowed elimination rules for proposition-valued inductives.
  Concretely, built-in `Nat` uses con-leche's set-theoretic `omega` and finite ordinals,
  whereas a user-declared `MyNat` with zero/successor constructors follows the ordinary
  constructor/least-fixed-point route. Both are deeply represented: their constructor
  functions and recursors use the source's represented abstractions and application.
  Do not identify their underlying sets merely because they are isomorphic, or substitute
  an alternative encoding for either. An isomorphism may justify a checked optimization
  while preserving the specified denotation; it does not change the semantic contract.
- **Representation changes need certificates.** Propositional views of Boolean controls,
  finite-ordinal arithmetic, and direct constructor assembly may be proved observations or
  optimizations of the deep embedding. They must not silently replace it. In particular,
  tagged natural values and von Neumann ordinals are not literally the same sets: using
  ordinal arithmetic requires a checked correspondence and compatible operations.

**Concrete counterexample: the Boolean shortcut.** Do not lower the data type `Bool`
itself to MM0 propositions, replace its data equality by logical equivalence, or replace
its recursor by logical case splitting as its primary semantics. That was an independently
chosen representation in the experimental lowerer, not con-leche's deep Boolean value
representation. Bool values must follow the source's ordinary inductive interpretation.
The proposition that a deeply represented Boolean is true can have a direct logical view,
but only through a checked correspondence to that value. The agreed direct treatment of
`Prop` does not extend to treating `Bool` as `Prop`.

The Bool-as-proposition path and its schema/recursor/decision-proof shortcuts have been
removed from `Compiler/Proof.lean`, including the later Bool-specific rejection blacklist.
Unsupported source types now use the generic representation boundary. The regression suite
`tests/UnsupportedDataBoundary.lean` covers ordinary Bool, another enum, Option/List data,
aliases and unused binders/function schemas together. Generic direct-Prop reasoning remains.
The direct finite-ordinal expression path is not the full deep term interpretation.
The source's actual built-in Nat interpretation already uses finite ordinals; its represented
function values and recursor still have to follow `SetModel/Value.lean`. Their existing
Lean correspondence lemmas and checked MM0 laws are useful groundwork, but do not by
themselves certify the full deep translation. The finite-trace operation has a checked
source correspondence and an independent check of its actual MM1 bodies in `Semantic`
(details below). These checks do not enforce a production V-recursion certificate or certify
general term translation, represented function schemas, or every result type. The next
foundational priority is the generic inductive interpretation and its fidelity obligations;
extend that interface instead of adding more type-specific semantic shortcuts.

The orchestrator owns definition/representation changes and their fidelity review. Proof
workers may lower proofs and add checked generic proof lemmas against that interface; they
must return missing semantic operations to the orchestrator rather than redefine them.

### Prop interface: direct logic and deeply represented truth values

**Agreed exception to uniform data treatment.** Propositions and proofs may use a direct
logical lowering path: a source `P : Prop` gives an MM0 formula `L(P)`, and a source proof
gives an MM0 proof of that formula under the translated context. This is the intended
interface, not a decision to erase the deep semantic meaning of propositions.

- **Both views exist.** The deep denotation `D(P)` is con-leche's truth-value set:
  `truthVal (L(P))`, extensionally `unitSet = {pt}` when the formula holds and `empty`
  otherwise. The represented Prop universe contains these truth-value sets. A proof's
  denotation is `pt`, with membership in `D(P)` established from its logical proof.
- **The bridge is a proof obligation.** Under the translated typing context, establish
  `L(P) <-> pt ∈ D(P)` and that `D(P)` belongs to the represented Prop universe. The
  correspondence must compose with substitution, connectives, dependent quantification,
  equality/transport, proof irrelevance and the source's `piV`/`lamV` regimes. It is not
  sufficient to check only the generated logical proof.
- **Propositions as values remain deep.** Passing `P` to a represented function, storing it
  in data such as `List Prop`, or using it as an index passes/stores the truth-value set.
  An object-level binder `forall P : Prop, ...` ranges over that represented universe with
  its typing guard; a compiler-level formula schema is not a substitute for this binder.
  For a represented proposition variable `p`, its logical view is `pt ∈ p`, with the
  corresponding Prop-universe typing evidence available.
- **Proof fields retain their typing.** A subtype or other dependent constructor has its
  actual source layout, a data field in its represented type, and a proof field denoting
  `pt`. Direct logical evidence discharges that proof field's membership obligation.
  Constructor/projection/recursor laws reuse the evidence; proof irrelevance does not
  authorize dropping dependent typing or conversion obligations.
- **No separate proposition-syntax reflection layer.** Translate logical structure directly
  and cross the checked formula/truth-value bridge when term semantics needs a value.
  This does not authorize trusting host computation for `decide` or other reductions:
  their uses still need the appropriate checked computation/correspondence laws.

**Current implementation status:** `lP` and `lPf` already provide a direct formula/proof
path for the supported fragment. `lC` now obtains value-position propositions from the
actual source `truthVal`, the Prop-universe value from `univZero`, and supported proof
values from `pt`, through the ordinary definition registry and the exact source instance.
It validates a proof's proposition before erasure, so unsupported source data cannot
bypass its boundary by occurring in a proof. `prop-boundary-check.sh` builds MM0 targets
from these actual production outputs and checks introduction, elimination, typing and
propositional-equality connections with the existing source proofs. This check is part of
the full gate and uses separate artifacts from the main lowering run.

The current ambient-instance slice also rejects operations from a different source
`SetTheory` instance or domain, and native universe/equinumerosity predicates under a
different membership relation. It must not drop these arguments and silently conflate
models. The boundary tests cover both expression entry points and complete theorem/schema
contexts, including explicitly supplied instances unavailable to typeclass search.

Internal object-level Prop quantifiers now range over guarded truth-value-set variables.
Their value view retains the variable itself; their logical view is `pt` membership.
Lambda/application and existential proof rules discharge the universe guards with source
typing laws and convert logical/value views with checked source membership laws. Ten nested
quantifier fixtures in `tests/PropBoundary.lean` exercise instantiation, introduction,
elimination and substitution, and their actual production outputs are MM0-verified by the
boundary script. They are not emitted as formula-schema substitutes for object binders.

The uniform bridge for all source terms, proposition-valued data structures and arbitrary
dependent proof erasure remains an open fidelity obligation. These boundary certificates
do not prove general compiler correctness or the complete deep `Denotes` interpretation.
The full fidelity gate must not treat the existing path as already certified.

### Keeping the compiler small

The compiler only has to handle the part of Lean that con-leche's exported proofs actually use.

- **Monomorphize aggressively.** Instantiate universe-polymorphic constants, type classes and
  generic definitions at their concrete uses, so the compiler does not need to interpret
  polymorphism that the proofs do not need.
- **Port the stubborn parts by hand** in MM0, or **rewrite their Lean source** so that they fall
  inside the subset (for example, replacing a tactic-heavy proof by a direct one, or
  well-founded recursion by structural recursion).
- **Measure first.** A census of what the exported terms contain decides what the compiler must
  support (milestone L1).

## What carries over

Built so far (all in `mm0-lean4/`, no dependencies, mainlinable):

- **MM0 in Lean 4**: the derivability spec (`MM0/Spec.lean`, with fixes to `mm0.mm0`'s gaps),
  the `.mm0` parser (`MM0/Parse.lean`, fuzzed against mm0-rs and mm0-c), generic soundness
  (`MM0/Model.lean`, `MM0/Sound.lean`), ports of the Lean 3 `model.lean` and `mm0b.lean`.
- **A verified `.mmb` checker** (`MM0/Check.lean`, `checkFile_sound`) and an `.mmb` reader
  (`MM0/MMB.lean`). They check `set.mmb`, `hol.mmb`, `peano.mmb` and `lean.mmb`, and the kernel
  checks `set.mmb` (`MM0Examples/SetProof.lean`). This is a second, independent verifier for the
  final `.mmb`.
- **A model of `set.mm0` in ZFC** (`MM0Examples/SetModel.lean`): the set theory we lower to has
  the intended semantics.
- **Tools**: `mm0-lean check`, `dump`, `lean` (an `.mm0` as a Lean `Env`), `verify`,
  `leanproof` (a kernel-checked `Env.Proof`), `genmm0` (an `.mm0` from an `.mm1` and its `.mmb`).
- **con-leche** pinned as a dependency of `con-leche/` (`bc66761`), the source of the Lean
  declarations to export.

## Milestones

### L0: Set theory in MM0
- [x] Tarski–Grothendieck chosen over con-leche's exact ω-chain: it is set.mm's standard, and it
      puts a universe above the chain, so con-leche's `∀ V [SetTheory V]` theorems apply to a set
      `V` inside MM0 with no compiler special case. Slightly stronger than con-leche's assumption.
- [x] `con-leche/settheory/tg.mm0`: imports `examples/set.mm0` (ZFC) and adds definitions
      (subset, Kuratowski pair, equinumerous by a set of pairs, Grothendieck universe as in
      con-leche's `IsTGUniverse`) and one axiom, `ax_groth`. Accepted by our parser and mm0-rs.
- [x] Its model (`con-leche/Semantic/TGModel.lean`, `model_of`, standard axioms only): in any
      `TG` structure (ZFC with every set in a Grothendieck universe). The ZFC part is reused from
      `SetModel.model_of` through the new generic API `mm0-lean4/MM0/Extend.lean`
      (`Model.Of.transfer`: models agreeing on an environment's terms; `Model.Of.append`: add the
      new declarations). Only the 6 definitions and `ax_groth` are checked.
- [x] The assumption in con-leche's own terms (`con-leche/Semantic/TGTheory.lean`):
      `TGTheory V` is con-leche's `ConLeche.SetTheory V`, field for field, plus `groth` (every set
      is a member of a set satisfying con-leche's `IsTGUniverse`). `TGTheory.toTG` derives the
      ZFC axioms in `set.mm0`'s form (replacement and separation from con-leche's `image`/`sep`,
      choice from `schoice`, infinity from a universe) and `ax_groth`, so `tgModel_of` models
      `tg.mm0` from `TGTheory` alone. `TGTheory` is satisfiable given an inaccessible cardinal
      that is a limit of inaccessibles (equivalently, a set model of TG); con-leche's
      `SetTheory` (Carneiro's ZFC + ω inaccessibles) is a step weaker.

### L1: Export and census
- [x] Export the Fragment's `model_exists` and `no_false_constant` with their dependencies
      (`lake env leanexport`, 80 MB, 9 s); census tool `con-leche/Census.lean`, report in
      `con-leche/census/`.
- [x] Census results:
      - 6,656 declarations: 2,388 in `Fragment.*`, 4,268 from Lean core (mostly `List`, `Nat`,
        `Eq` lemmas). 3,753 are universe-polymorphic, almost all from core.
      - Axioms: only `propext`, `Classical.choice`, `Quot.sound` (and the `Quot` primitives).
      - 179 inductive types: 31 recursive, 25 indexed, 12 reflexive (`Acc`, the rules, `BT`), one
        mutual block of the Fragment's own (`Red`/`DefEq`/`DefEqLams`/`DefEqIn`/`Infer`, 5-way,
        indexed, reflexive, plus their `.below`), and one nested type (`Lean.Syntax`, from core,
        none in the Fragment's own code).
      - Present: well-founded recursion (`WellFounded.fix`, `Acc.rec`), `decide`, `omega`
        (`Lean.Omega`), 434 projection nodes, 3,255 `let` nodes, 59 `Nat` and 150 `String`
        literals.
      - Size: 1.46M expression nodes shared, **110M as trees**; the largest single values are
        `omega`/`simp`-generated `_proof_` helpers of up to 3.5M tree nodes.
- [ ] Consequences: the compiler must keep sharing all the way into the `.mmb` (`Save`/`Ref`),
      and checking it in Lean needs the backlog's streaming checker. Candidates to rewrite first:
      the largest `omega`/`simp` proofs. Lean core is two thirds of the declarations: decide per
      family whether to compile, replace, or port it by hand. The hard inductive is the mutual
      rule block, not nesting.
- [ ] Monomorphization pass: list every polymorphic constant and type class that is used, and the
      instances needed.

### L2: The semantic library
- [ ] con-leche's operators and laws as MM0 definitions and theorems over set.mm: truth values,
      `pt`, graphs, `piSet`, `app`, the universe chain, `typeU`, `piV`/`lamV`.
- [ ] Inductive types, **once, generically**: an inductive declaration's specification
      (parameters, indices, constructors and their argument types) as data in MM0, like
      con-leche's `IndSpec`, and one theorem over set.mm: for every valid specification, the
      least-fixpoint set, its constructors and its recursor satisfy the recursor's typing rule
      and the ι-equations. This is the MM0 counterpart of con-leche's uniform fixpoint route
      (`LfpSet`, `IndSem`, `IndRec`). It covers what the census found: indexed families,
      reflexive types (the rule inductives, `Acc`), and mutual blocks (the 5-way rule block).
      Per inductive, the compiler then emits only the specification, a proof that it is valid
      (positivity, universe constraints) and an instance of the theorem.
      Everything about recursive functions rests on this: in the kernel they are recursor
      applications (also `brecOn`/`below`, and `WellFounded.fix` via `Acc.rec`), proofs about
      them are recursors with a `Prop` motive (the induction principle on the fixpoint set), and
      computing with them is ι-reduction (the ι-lemma). This includes con-leche's type checker
      in L6.

**Where the set-theory library comes from (decided 2026-11-27).** Not from Metamath's
`set.mm`. Translating it (`mm0-hs from-mm -f`) works and its proofs pass `mm0-lean verify`, but
its definitions arrive as axioms (87 for a small slice) that would need a bridge onto `tg.mm0`,
it brings a second vocabulary, and it costs a 52 MB dependency and a GHC 8.6 toolchain.
con-leche's `SetTheory/Derive` already proves the library from `SetTheory`, in con-leche's own
vocabulary, and the compiler has to lower such proofs anyway. So the library is the lowering of
`Derive`, plus the hand-proved MM0 primitives of the term bridge. The trusted base stays
`tg.mm0`.

**Choice (decided 2026-11-27).** con-leche uses Lean's `Classical.choice` over all of `V`
(`schoice`, `empty`, the model of Lean's own choice in `Kernel/StdAxioms`), which no ZFC term
expresses. So `tg.mm0` adds global choice: `term gch (A: class): class` with `ax_gch1` (it is a set),
`ax_gch2` (a member of `A` when `A` has members) and `ax_gch3` (extensionality).
`Classical.choose (h : ∃ x, p x)` lowers to `gch {x | p}`, with no ε-elimination in the
compiler. (A first version was Hilbert's ε, binding `x` itself; but then α-variants of `eps x p`
are not provably equal. `gch` binds nothing, so renaming is class abstraction's `cbvab`.) It
is the first-order form of con-leche's own meta-level assumption, conservative over the rest
(global choice over ZFC), and `TGModel` interprets it by `Classical.epsilon`, so `TGTheory` is
still the only assumption.

**Order.** Lowering `Derive` needs, by hand, only what its proofs are written in terms of:
1. [x] A logic kit over `tg.mm0`: `settheory/zfbase.mm1`, generated by `gen-zfbase.sh` from the
   logic and class-theory part of `examples/peano.mm1` (about 700 theorems), moved onto
   `tg.mm0`'s declarations. Its `.mmb` (a build artifact) verifies against `tg.mm0`.
2. [x] `SetTheory`'s fields, `settheory/fields.mm1`: `upair`, `suni`, `power`, `img` as classes
   (tg.mm0's `set` is pure, so no set-valued terms), each with its membership law and a proof
   that it is a set (`isset`), from `tg.mm0`'s axioms; `ext` is `ax_ext`, `regular` restates
   `ax_reg`. Along the way: separation, `{a}`, the empty set, `cvinj`. `img` takes a class
   with a bound variable (what a Lean `V -> V` lowers to) and is a set unconditionally. Not
   `univChain`, which is indexed by `Nat`.
3. [x] The recursors of the logical inductives, `settheory/recursors.mm1`: `False`, `And`, `Or`,
   `Iff`, `Exists` and `Eq` (at sort `V`) with a `Prop` motive, in Lean's shape under stable
   names (`Or_rec`, `Eq_rec`, ...) for the compiler to target. Not recursive, so no `IndSpec`
   theorem. `Eq` at other types waits for their interpretation (L3).
4. [ ] Lower `Pair`, `Sep`, `Empty`, `Choice`, `Graphs`, `Pt` (and probably `Lfp`, `LfpFam`,
    `Univ`, `Universe`, `Quot`).
   The six-module `Core`/`Empty`/`Pair`/`Sep`/`Pt`/`Graphs` milestone now lowers
   with zero failures, compiles and verifies. Dependency scheduling emits the required
   Universe closure lemmas without silently dropping any theorem of an explicitly requested
   module. The full gate covers Core and all 17 Derive modules and remains failing.
   Constant-result data recursion and conditional source model-field contracts now have
   checked generic paths (below). Universe, Omega, Natrec, Tg, Univ and LfpFam also lower
   completely in this conditional slice. Source-backed finite carriers and checked contextual
   computation now also complete TypeU (40/0) and Sigma (25/0). The latest full scope has
   250 lowered / 30 failed: Quot 0/15 and LfpTuple 2/15. Remaining blockers are ordinary
   inductive interpretation (including QuotRel), quantified/higher-order
   function values, and complete source/model fidelity. No source roots were removed to
   obtain these counts. The complete gate run verifies the emitted subset against `tg.mm0`
   (6,198 declarations / 6,069 proofs), and all six semantic boundary certificates pass.
   `GATE FAIL` remains the correct result because the 30 roots and the general semantic
   definition-fidelity certificate remain incomplete. `LOWER_DEBUG=1` splits subproofs for diagnosis.
5. [ ] Bootstrap finite-ordinal arithmetic in MM0, then port the source's actual built-in
   Nat values, `natSuccV`/`natRecV`, their typing and computation laws from `SetModel/Value.lean`.
   Preserve the distinction between ordinal values and represented function graphs. Prove
   the correspondence before using arithmetic shortcuts. The checked `nat-prelude.mm1`
   provides ordinal-domain groundwork, not the whole deep interpretation. Keep fidelity
   evidence connected to the actual emitted definitions and their uses; isolated Bool/Nat
   correspondence wrappers have been removed rather than retained as unused certification.
   `Semantic/RecursionSource.lean` proves finite-trace existence/endpoint uniqueness and
   equality with source `natrec` on all inputs, including the source empty default outside
   omega. It composes with the genuine `natRecV_app` tower law under its original motive,
   base, step, and index membership premises. Generic injective value encodings also have
   source-side recursion/tower correspondence theorems, including the native Nat encoding
   by `vnat`; these mathematical results are not preprocessing passes in the compiler.
   `Semantic/RecursionFidelity.lean` independently checks the four actual MM1 bodies/telescopes;
   the separate regression checks the source correspondence theorems. These checks are
   not invoked by the compiler. The remaining work includes compositional denotation of class
   schemas, the native Nat/finite-result term encodings, and the full represented function interface.
6. [ ] Represent the source instance's `univChain` field and its laws through the model-record
   interface. Iterating `ax_groth` along omega can construct a chain for an explicitly
   constructed source model; it must not silently replace an arbitrary input instance's
   chain. Any model specialization must be explicit and checked at the source boundary.
   The conditional natural-function-field interface is implemented: metadata discovers the
   supplied source projection and its proof fields; a bound graph parameter and those laws
   appear explicitly in the target theorem. `Semantic/ModelSource.lean` supplies shared
   source graph/value producers and proves their application laws. Compiler metadata may
   reference these definitions; their semantic sanity checks run independently in `Semantic`.
   First-class values use source lamV rather than the raw graph. Definitions
   capture graph parameters explicitly, and citations discharge the same caller contract.
   `tests/ModelBoundary.lean` checks actual source projections/citations, including missing
   and foreign-contract rejection. This is not a complete represented SetTheory record or
   a proof of whole-model fidelity; that obligation remains open.
7. [ ] Rewrite `Derive`'s `omega` calls with explicit `Nat` lemmas, then lower `Omega`,
   `Natrec`, `Tg`, `TypeU`, `Sigma`, `LfpTuple`.

### The term bridge: a hand-proved MM0 core

A library proved by hand in MM0 (`.mm1`, checked as `.mmb`) between Lean's kernel terms and their
set-theoretic meaning, so that the compiler's output is a thin layer of instantiations rather
than repeated proofs. It is the MM0 counterpart of con-leche's term-to-set bridge
(`ConLeche/Semantics/`, the Fragment's `Interp`). Expected contents:
- one lemma per kernel construct: the meaning of a variable, sort, constant at given levels,
  application, λ, Π, `let`, projection, literal;
- conversion as set equality: β, η, ζ, δ (unfolding a constant), ι (from the generic recursor
  theorem), proof irrelevance, and congruence lemmas for each construct;
- universe-level instantiation: interpreting a monomorphized instance agrees with instantiating
  the polymorphic constant's meaning, so monomorphization is justified by one lemma, not per
  instance;
- the generic recursor theorem (L2) and its instantiation API.
The compiler targets this API; each lowered proof step cites one bridge lemma. What lowered
proofs would repeat at scale goes into the bridge instead.

#### Checked data recursion in the supported source slice

`settheory/recursion.mm1` defines finite graphs/traces for a class-valued step expression
depending on a natural index and previous value. The selector `nrc` chooses a trace endpoint
on omega and returns the existing empty-set representation off omega. The proof library
constructs zero traces, fresh-key extensions and bounded restrictions. After the actual
source bootstrap, `recursion-nat.mm1` proves trace existence, cross-trace uniqueness,
zero/successor computation, ordinal trichotomy and guarded result-carrier preservation.
Existence/typing requires the proved base and step conditions; none of these are new axioms.

`Semantic/RecursionSource.lean` defines the source meaning of precisely these finite traces,
with their actual left-associated conjunctions and substitutions. Its proofs construct
the graph of the exact source `Tower.natFibre` lift of an iteration, prove endpoint
uniqueness, and identify the selector with source `natrec` for a curried represented step.
That equality also holds outside omega, where both definitions return `empty`. Composing
with source `SetModel.natRecV_app` retains all four genuine typing premises; the motive,
base and step contracts are not assumed away.

`Semantic/RecursionFidelity.lean` independently reads and checks the actual
`nrval`/`nrfun`/`nrtrace`/`nrc` telescopes and explicit-prefix bodies. It interprets the bodies
in the current `TGTheory` carrier convention (`V : Type`), checking instantiated `kp_iff` views
for native pair predicates and kernel-checking equality with the source factories. The separate
regression instantiates the V-valued and encoded-Nat recursion correspondence theorems;
production lowering does not invoke these semantic audits. The source mathematical theorems
remain universe-polymorphic, and the semantic library imports no compiler modules.
`tests/RecursionFidelity.lean` runs through the definition gate and integration suite and
rejects seven changed-definition cases, including swapped schema binders, pair coordinates,
step substitution and the off-domain default. This local operation check still assumes the
primitive/class interface; it is not the missing general compositional denotation theorem
for all emitted class schemas and native data encodings. The definition gate remains red.

The compiler uses this API for data-valued `Nat.rec` with already represented constant V or
Nat result types and source-backed finite scalar carriers. Schematic function application at
compound class arguments uses the checked class-substitution operator `sbsc`, not a replacement representation of source
function values. Schemas also retain pointwise source typing contracts in addition to
sethood, so natural range evidence is not invented for opaque function parameters.

Source expression dispatch normalizes head beta redexes to stability, rather than relying
on a fixed number of passes. Source definitions are eta-expanded before their parameters
are classified, so a function alias cannot be registered as a scalar definition. Neither
operation uses a datatype/source-name whitelist. Proof-irrelevance normalization of HEq
validates both supported proposition types and kernel-checks the source certificate;
heterogeneous data equality still requires the deep type interface.

`Compiler/Recursor.lean` recovers structural recursion from actual source equation metadata.
It accepts only exact predecessor calls with unchanged parameters, builds a primitive
recursor view at an actual Nat argument, and kernel-checks equality to the source call.
Argument-wise equation matching preserves the actual parameters even when different calls
compute to the same value. Constructor-specialized nonrecursive case splits use the same
checked view; ordinary aliases are not wrapped in artificial recursion. Exposed equation-compiler
projections may be re-folded only through another kernel-checked equality. Unsupported
recursion shapes, unresolved equation hypotheses and unrepresented result types are rejected. The CLI
loads equation environment extensions; no source-definition name table is used.

`tests/DataRecBoundary.lean` checks these production paths, including complete source
dependencies for `vnat_inj`, `natrec_vnat` and `natrec_empty`. The shared
`semantic-boundary-check.sh` runner compiles and MM0-verifies its output, and both the full
gate and integration suite run it. This source-slice recursion support is not the completed
first-class `natRecV` abstraction tower, generic inductive recursor, or whole-compiler
fidelity proof. Those obligations remain open.

The finite constant-functor base case in `Compiler/Finite.lean` reflects one nonrecursive,
nonindexed inductive block with instantiated parameters and independent proof fields.
`Semantic/FiniteSource.lean` uses the pinned source tuple-tower/tagged-sum factories and proves
the carrier-fold equality in the independent semantic library. Compiler metadata may reference
the shared source constructor definitions. Constructors retain proof-point
payloads; typing requires every source proof field. Runtime elimination keeps actual source
`lamV`/`app`, and finite schema ranges carry explicit typing contracts. The 56-root strict
`FiniteDataBoundary.lean` suite includes independent user datatypes and source Fib controls.
This base case does not yet support data fields, recursive/indexed/mutual/nested families,
or inductive propositions.

Proof conversion can replace a definitionally reflexive equality proof by a kernel-checked
source `Eq.refl`, validating the original endpoints and instance. More general supported
equalities may be proved by checked contextual computation of those endpoints. In particular,
a constant-step natural iteration reduces at a nonzero index only with actual natural and
nonzero evidence; index/previous-dependent steps retain their dependencies. Finite beta
reduction requires domain membership, which may be derived for reflected nullary constructors
but is not invented for arbitrary values. `SourceReflexivityBoundary.lean` and
`SigmaConversionBoundary.lean` check these paths, their missing-evidence rejections, and both
complete source Sigma Fib roots. The production and integration gates run all six semantic
boundary modes: `prop`, `recursion`, `model`, `finite`, `reflexivity`, and `conversion`.

**Principle: lowering level or MM0 API.** Lowering is a program, so repeating an argument per
instance costs no effort; the question is where each generic argument lives.
- **In the compiler**: it emits a proof per instance. Cheap to write (ordinary programming,
  untrusted, checked by MM0), but the output and the checking time grow.
- **In the MM0 API**: one hand-proved parameterized theorem, instantiated by the compiler.
  Smaller output and faster checking, but laborious to prove, and MM0 parameterizes only over
  expressions, so a generic argument must be stated over data encoded in set theory (like an
  `IndSpec`).
- Choose the API when it substantially cuts output size or checking time and states cleanly
  (the recursor theorem: large per instance, 179 inductives, natural over `IndSpec`). Leave it
  to the compiler otherwise (per-arity congruences, per-definition unfolding). Monomorphization
  can go either way: one level-instantiation lemma if it states cleanly, otherwise re-emitted
  instances.

### L2s: Sanity check of the initial model, in Lean
Independently of compiler execution, check in `Semantic` that the MM0 environment we lower
into is sound and means what con-leche means. These remain required fidelity obligations
for the full gate, rather than checks inserted into the lowerer.
The only axioms are set theory's (set.mm's ZFC and `ax-groth`). Everything else added to the
environment is a definition (the semantic library, the statement layer) or a theorem with an
MM0 proof (the hand-ported parts), so soundness is checked once, for the axioms.
- [ ] Soundness: assuming con-leche's `SetTheory V` instance, build a `MM0.Model` of the
      environment as the parser produces it and prove `Model.Of`, as
      `MM0Examples/SetModel.lean` does for `set.mm0`. With `MM0.Env.Proof'.sound`, everything
      derivable is true in every `SetTheory`, so it is consistent relative to con-leche's own
      assumption.
- [ ] Fidelity: the model reads each MM0 operator as con-leche's Lean operator (`pt`, `graph`,
      `piSet`, `app`, `univ`, `typeU`, `piV`, `lamV`, the fixpoint constructions, and in L5 the
      statement layer's `Expr`, `Decl`, `Checks`). A definition's case of `Model.Of`
      (`DefValid`) is then the statement that the MM0 definition means what con-leche's does,
      so the lowered proofs talk about con-leche's semantics, not lookalikes.
      The universe-predicate correspondence is now checked in `TGTheory.lean`:
      `equinumerous_of_eqnt` extracts a total function from a bijection graph;
      `eqnt_iff` and `tgu_iff` establish both directions against con-leche's
      definitions. Their axioms are only `propext`, `Classical.choice`, and
      `Quot.sound`. This certifies the universe mapping, not all emitted `dc_`/
      `dw_` definitions; the definition gate remains failing for that backlog.
- [ ] The backlog's generic lemma (interpreting a new definition by its body preserves
       `Model.Of`) makes adding definitions mechanical: soundness is untouched, and only each
       definition's fidelity statement needs proving.
- [ ] Gate fidelity for the actual emitted definitions and the represented source statements,
      with complete coverage of their dependencies. Each representation change or optimized
      lowering must have the checked source/target correspondence. Proof-file verification,
      absence of hand-written `dc_`/`dw_` definitions, and building independent semantic lemmas
      are necessary checks but do not establish that coverage. The full gate must stay red
      while either proof lowering or semantic fidelity is incomplete.

### How Lean terms are interpreted

The compiler follows con-leche's own interpretation, under the binding rule above:
- **Functions are graphs.** `fun (x : A) => b` denotes `{(a, ⟦b⟧(x := a)) | a ∈ ⟦A⟧}` (`graph`,
  `lamV`); `(x : A) → B x` denotes `piSet ⟦A⟧ (fun a => ⟦B⟧(a))`; `f a` denotes
  `app ⟦f⟧ ⟦a⟧`. β and η are the `SetLib` laws `app (graph F A) a = F a` and
  `graph (fun x => app f x) A = f`.
- **Proofs are the point.** Every proof, and every function returning proofs, denotes `pt`
  (proof irrelevance, `lamV`'s proposition regime). A theorem's work is showing its statement's
  denotation is nonempty, so lowering a proof never builds a large set. Direct MM0 logical
  proofs discharge this through the checked Prop interface above; propositions that occur
  as values still have their deep truth-value denotations.
- **Inductive types are least fixpoints, recursors are recursion on them.** Constructor values,
  partial applications and dependent field telescopes follow con-leche's generic specification
  semantics, with no independently invented per-datatype implementation. Source-designated
  built-ins follow their explicit semantic clauses. A recursive function
  (in the kernel, a recursor application) denotes the set-theoretic function defined by
  recursion on the fixpoint set (con-leche's `IndRec`); ι-reduction is a lemma about it.
- **Well-founded recursion** reduces to `Acc.rec`: `Acc` is a proposition, so its proofs are
  `pt`, and the recursor is well-founded recursion in set theory. No separate mechanism.
- **Universes** are fixed by monomorphization, so a large function (`Type → Type`) lands in a
  definite `typeU (n + 1)`.
- **Computation costs proof steps.** Proofs that compute (`decide`, `rfl` needing unfolding)
  turn each unfolding into an MM0 equality. Rewrite those proofs when they are large.

### Compiler output and modularization

Almost nothing compiled goes into the trusted `.mm0`: it holds set theory, the semantic
library, the statement layer and the final theorem. Every compiled con-leche lemma is a local
theorem of the proof file. So modularization is about the proof side:
- **One proof module per Lean module.** The compiler follows Lean's module graph
  (`Fragment.Syntax`, `Fragment.Rules`, `Fragment.Sound`, …, and the core modules they use).
  Each module's definitions and lemmas go in one module, which imports its dependencies; a top
  module proves the final theorem.
- **Emit `.mmb` directly**, one per module: compact, and it keeps the sharing (`Save`/`Ref`)
  that the census shows is essential (1.46M shared nodes, 110M as trees). An unverified linker
  joins them into one `.mmb` (mm0-c reads a single file; term and theorem ids are renumbered).
- **Monomorphized instances** go in the module that first needs them, or a shared instances
  module, so modules never duplicate them.
- **Checking**: each module's `.mmb` during development; the linked `.mmb` against the trusted
  `.mm0` with mm0-c and with `mm0-lean verify` (compiled code, not the kernel). If `verify` is too
  slow on heavily shared terms, that is when the backlog's streaming checker is needed.

### L3: The compiler, core fragment
- [x] First slice, `con-leche/Compiler` (`lake exe lower`), checked by `lower-check.sh` and
      `tests/run.sh`: con-leche's `SetTheory`-level theorems. `V`-terms lower to classes (`cv x`,
      the bridge's `upc`/`unc`/`pwc`, `gch {x | p}` for `Classical.choose`; con-leche's
       first-order definitions become local MM0 definitions). Proofs lower in deduction form `G -> P`: hypotheses as
      projections, λ as `exp`/`iald`, application as `mpd` or instantiation (`eale`, or `isset`
      with `eexda`), the logical eliminators, `Eq.rec`/`Eq.mpr`/`congrArg` by congruence, and
      `eqv` for α-renaming (every lowering picks fresh names; `eqv` reconciles them). All of
      `Derive.Empty` and `Derive.Pair` (18 theorems; `empty_exists` hand-ported in the bridge)
      verify against `tg.mm0`.
- [x] `Core` too (22 theorems with `Empty` and `Pair`, all verified). Also handled: `if` on `V`
      (the bridge's `ifc`), `dite` in proofs (case split), `if`'s equation lemmas, `eq_true` and
      friends, function equality (pointwise), `congrFun'`/`congr`, `image` (the bridge's `imgc`
      with its `mem_image` schema), a cache so one Lean expression lowers to one MM0 expression.
       Generic theorems are emitted as MM0 schemas and cited, with large subproofs extracted
       into auxiliaries to respect MM0's bound-variable limit.
- [x] `Sep`, `Pt` and `Graphs` compile and verify with their required dependencies.
       `IsTGUniverse`'s function/graph correspondence is checked in Lean, and graph-witness
       elimination uses checked MM0 evaluator laws. The earlier `?a: {nat}` failures are fixed.
- [ ] Complete the generic deep term/inductive interpretation before extending the transitional
       type-specific semantic rules. Keep the full proof and fidelity gates failing until both
       obligations are discharged.
- [ ] λ, Π, application, `let`, sorts and levels (monomorphized), definitional unfolding, β, η,
      proof irrelevance. Interpretation of a constant as an MM0 definition, and a set.mm proof
      that its value is a member of its type.
- [ ] Tested on small Lean files first, then on Fragment modules with no inductives.

### L4: The compiler, inductives and the rest
- [ ] Inductive types, constructors, recursors, ι-reduction, structures and projections, in the
      forms the census finds.
- [ ] `propext`, `Quot`, `Classical.choice`.
- [ ] Literals and accelerated arithmetic, if the census needs them, with efficient set.mm
      arithmetic (cf. `examples/peano_hex.mm0`).
- [ ] The parts ported by hand or rewritten in the Lean source.

### L5: The Fragment's theorem
- [ ] The statement layer for the Fragment: `Expr`, `Decl`, `Checks` and the conclusion of
      `model_exists` / `no_false_constant`, by hand, as an `.mm0`.
- [ ] Compile the Fragment. Prove that the compiled interpretation of its main theorem is the
      hand-written statement.
- [ ] Check the resulting `.mmb` with mm0-c and with `mm0-lean verify`.

### L6: Full con-leche
- [ ] The same for `ConLeche.main_no_False` in `ConLeche/MainTheorem.lean`: literals, projections,
      structure eta, nested inductives, the checker's own data structures.

## Open questions

- **Statement fidelity.** The hand-written `.mm0` must mean con-leche's theorem. Step 5 proves
  that the compiled interpretation of con-leche's statement equals it; decide how readable the
  data definitions (`Expr`, `Checks`, …) can be made.
- **Proof size.** Tactic output (`simp`, `omega`) and kernel reduction (`decide`, well-founded
  recursion, `Nat` literals) can make the lowered proofs very large. The census says how bad
  this is; the fix is rewriting the worst proofs or porting them by hand.
- **Universe levels.** Interpret each monomorphized constant at fixed levels (as con-leche's
  models do, `M : Name → List Nat → V`), so only finitely many universes appear.
- **Which MM0 verifier is trusted.** mm0-c, `mm0-lean verify`, or both. A large `.mmb` needs the
  streaming checker of the backlog if the Lean checker is to run in the kernel.

## Shelved: the theory T

The previous plan wrote Lean's typing rules as an MM0 theory **T** (`examples/lean.mm1`), and
checked it against con-leche: (S) sound for con-leche's set model, (A) adequate for its checker.
Lowering to set theory makes T unnecessary: there are no new axioms, so there is nothing to
prove sound. What was built for it stays in `con-leche/`: `T/lean.mm0` (generated by
`mm0-lean genmm0`, checked by our parser, mm0-rs and mm0-c), `T/lean.mmb`, and
`Semantic/T.lean`. A T-based design could be revisited if the compiler's proofs turn out too
large.

## Backlog

Not blocking; pick up when needed.

- **Streaming verified `.mmb` checker.** Today `MM0/MMB.lean` builds proof terms and
  `MM0/Check.lean` checks them. That is simple and sound, but it builds whole proof trees, loses
  the sharing of `Save`/`Ref` (shared subproofs are copied, worst case exponentially), and is slow
  for the kernel on large files. The efficient version runs mm0-c's stack machine directly over the
  bytes, with expressions shared through a store, and is proved sound by an invariant: every
  `proof e` on the stack or heap is derivable, every conversion is a valid `Conv`. No proof terms
  are built. It reuses the existing typing, `HasVar`, `SafeSubst` and conversion lemmas. Needed
  if the compiled con-leche `.mmb` is to be checked in the kernel.
- **`Env.Ok` checker.** `checkFile` gives `Env.Proof` but does not check well-formedness, which
  `Env.Proof'.sound` also needs. Add a computable `Env.Ok` check with its soundness proof.
- **Models of proof files.** Interpreting a new definition by its body preserves `Model.Of`. With
  that and the `Env.Ok` checker, `set_sound` can use `setProved` instead of assuming proofs exist.
- **Completeness of the reader.** The reader plus checker accepts every proof of `set`, `hol`,
  `peano` and `lean`. Nothing proves it accepts everything mm0-c accepts. Test more files, e.g.
  `mm0.mmb`, `peano_hex.mmb`.
- **Parser output is well formed.** Prove that the parser's output satisfies `Env.Ok`; today it
  is tested, not verified.
- **Cross-check `MM0/Spec.lean` against `examples/mm0.mm0`** rule by rule. Found so far: `DefOk`
  in `mm0.mm0` lets free variables of `free` sorts escape a definition, while mm0-c forbids
  dummies of `free` sorts and requires every free variable in the return dependencies.
- **Upstream reports.** The `mm0.mm0` gaps (side conditions read from the wrong context; unfolding
  without distinct dummies), the `mmb.md` error (unify streams are inline), and the mm0-rs issues
  found by the fuzzer (`mm0-lean4/README.md`).
- **`mm0b.lean` quirks.** The faithful port keeps its typo (`unfold` stated for `cong`) and empty
  `initial_state`. Add corrected versions next to it if the operational semantics is ever used.

## Risks

- **Lean features beyond the subset.** If con-leche's proofs lean on features that are hard to
  lower (nested inductives, heavy kernel reduction), the hand-ported and rewritten part grows.
  The census (L1) measures this before the compiler is built.
- **Proof size.** See the open question. Mitigations: sharing in the `.mmb` (`Save`/`Ref`),
  rewriting tactic-heavy proofs, efficient arithmetic.
- **Statement drift.** The hand-written statement layer and con-leche's Lean definitions can
  drift apart. Prevented by step 5's equality proof, rechecked in CI.
- **Upstream drift.** con-leche changes quickly. Pin a commit and update deliberately.
