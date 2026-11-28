# Plan: con-leche's consistency, lowered to set theory in MM0

## Goal

Verify con-leche's consistency (https://github.com/leanprover/con-leche) in Metamath Zero (MM0),
as a theorem of **first-order set theory**: set.mm's ZFC plus Grothendieck universes, nothing
else. The theorem is con-leche's own main theorem, with con-leche's own Lean proof, lowered to
set.mm proofs by a compiler.

```
con-leche (Lean definitions + Lean proofs)
   │ definitions ──(written by hand, audited)──> the statement layer: lean_conleche.mm0
   │ proofs ───────(compiled, untrusted)──────> set.mm proofs           lean_conleche.mmb
   ▼
MM0 checks the .mmb against the .mm0, over set.mm's axioms
```

Trusted: set.mm's axioms (plus `ax-groth`), the hand-written statement layer, and an MM0
verifier (mm0-c, or the verified checker in `mm0-lean4/MM0/Check.lean`). Untrusted: the compiler.
A compiler bug can only produce proofs MM0 rejects.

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
   and the conclusion (no accepted list of declarations proves `False`). Written by hand so it
   can be audited, kept as small as possible.
4. **The compiler** (untrusted). Reads Lean kernel declarations (exported with `lean4export`,
   which ships with the toolchain) and emits, for each declaration, its set-theoretic
   interpretation as an MM0 definition and a set.mm proof that the value's interpretation is a
   member of the type's. Definitional equality becomes set equalities; inductive types become
   least fixpoints, with their recursors and ι-rules; `propext`, `Quot` and `Classical.choice`
   become set.mm theorems.
5. **Closing the loop.** Run the compiler on con-leche (and the Lean core declarations it
   uses). This gives a set.mm proof of the interpretation of con-leche's main theorem. Then prove
   in MM0 that this interpretation is the hand-written statement of step 3.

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
- **con-leche** pinned as a dependency of `mm0-sanity/` (`bc66761`), the source of the Lean
  declarations to export.

## Milestones

### L0: Set theory in MM0
- [x] Tarski–Grothendieck chosen over con-leche's exact ω-chain: it is set.mm's standard, and it
      puts a universe above the chain, so con-leche's `∀ V [SetTheory V]` theorems apply to a set
      `V` inside MM0 with no compiler special case. Slightly stronger than con-leche's assumption.
- [x] `mm0-sanity/settheory/tg.mm0`: imports `examples/set.mm0` (ZFC) and adds definitions
      (subset, Kuratowski pair, equinumerous by a set of pairs, Grothendieck universe as in
      con-leche's `IsTGUniverse`) and one axiom, `ax_groth`. Accepted by our parser and mm0-rs.
- [x] Its model (`mm0-sanity/MM0Sanity/TGModel.lean`, `model_of`, standard axioms only): in any
      `TG` structure (ZFC with every set in a Grothendieck universe). The ZFC part is reused from
      `SetModel.model_of` through the new generic API `mm0-lean4/MM0/Extend.lean`
      (`Model.Of.transfer`: models agreeing on an environment's terms; `Model.Of.append`: add the
      new declarations). Only the 6 definitions and `ax_groth` are checked.
- [x] The assumption in con-leche's own terms (`mm0-sanity/MM0Sanity/TGTheory.lean`):
      `TGTheory V` is con-leche's `ConLeche.SetTheory V`, field for field, plus `groth` (every set
      is a member of a set satisfying con-leche's `IsTGUniverse`). `TGTheory.toTG` derives the
      ZFC axioms in `set.mm0`'s form (replacement and separation from con-leche's `image`/`sep`,
      choice from `schoice`, infinity from a universe) and `ax_groth`, so `tgModel_of` models
      `tg.mm0` from `TGTheory` alone. `TGTheory` is satisfiable given an inaccessible cardinal
      that is a limit of inaccessibles (equivalently, a set model of TG); con-leche's
      `SetTheory` (Carneiro's ZFC + ω inaccessibles) is a step weaker.

### L1: Export and census
- [x] Export the Fragment's `model_exists` and `no_false_constant` with their dependencies
      (`lake env leanexport`, 80 MB, 9 s); census tool `mm0-sanity/Census.lean`, report in
      `mm0-sanity/census/`.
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
   `Empty`, `Pair`, `Sep` and `Core` lower and verify. `IsTGUniverse` lowers to
   `wtgu` (the set, not `cv` of it). The bridge derives `wtgueq`/`wtgueqd` by
   `add-eqd-thm`, after registering `weleqd` for `wel`. `Pt` and `Graphs` lower
   (0 failed), including the five `*_mem` theorems. mm0-rs still rejects them:
   instantiating the universe variable rewrites `wtgu` with `wtgueq`, but the
   fresh name of the cited statement is not a dummy of the caller (`unknown U35`),
   and the equality proof under `eale` is not yet the hypothesis `cveq` expects.
   Six `Graphs` theorems still fail with `?a: {nat}`. `LOWER_DEBUG=1` splits subproofs.
5. [ ] Lean's `Nat` as ω, by hand: induction, the recursion theorem, the ι-equations (the first
   case of the `IndSpec` theorem).
6. [ ] `univChain`, by iterating `ax_groth` along ω.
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
Before any proof is lowered, check in Lean that the MM0 environment we lower into is sound and
means what con-leche means.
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
- [ ] The backlog's generic lemma (interpreting a new definition by its body preserves
      `Model.Of`) makes adding definitions mechanical: soundness is untouched, and only each
      definition's fidelity statement needs proving.

### How Lean terms are interpreted

The compiler follows con-leche's own interpretation:
- **Functions are graphs.** `fun (x : A) => b` denotes `{(a, ⟦b⟧(x := a)) | a ∈ ⟦A⟧}` (`graph`,
  `lamV`); `(x : A) → B x` denotes `piSet ⟦A⟧ (fun a => ⟦B⟧(a))`; `f a` denotes
  `app ⟦f⟧ ⟦a⟧`. β and η are the `SetLib` laws `app (graph F A) a = F a` and
  `graph (fun x => app f x) A = f`.
- **Proofs are the point.** Every proof, and every function returning proofs, denotes `pt`
  (proof irrelevance, `lamV`'s proposition regime). A theorem's work is showing its statement's
  denotation is nonempty, so lowering a proof never builds a large set.
- **Inductive types are least fixpoints, recursors are recursion on them.** A recursive function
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
- [x] First slice, `mm0-sanity/Lower` (`lake exe lower`), checked by `lower-check.sh` and
      `tests/run.sh`: con-leche's `SetTheory`-level theorems. `V`-terms lower to classes (`cv x`,
      the bridge's `upc`/`unc`/`pwc`, `gch {x | p}` for `Classical.choose`; con-leche's
      definitions are expanded). Proofs lower in deduction form `G -> P`: hypotheses as
      projections, λ as `exp`/`iald`, application as `mpd` or instantiation (`eale`, or `isset`
      with `eexda`), the logical eliminators, `Eq.rec`/`Eq.mpr`/`congrArg` by congruence, and
      `eqv` for α-renaming (every lowering picks fresh names; `eqv` reconciles them). All of
      `Derive.Empty` and `Derive.Pair` (18 theorems; `empty_exists` hand-ported in the bridge)
      verify against `tg.mm0`.
- [x] `Core` too (22 theorems with `Empty` and `Pair`, all verified). Also handled: `if` on `V`
      (the bridge's `ifc`), `dite` in proofs (case split), `if`'s equation lemmas, `eq_true` and
      friends, function equality (pointwise), `congrFun'`/`congr`, `image` (the bridge's `imgc`
      with its `mem_image` schema), a cache so one Lean expression lowers to one MM0 expression.
      Theorems generic in a predicate, function or proposition are inlined at each use.
- [ ] Next: inlining copies a generic proof (e.g. `mem_sep`) at every use, and some `Graphs`/`Pt`
      theorems then exceed MM0's 55 bound variables per theorem. Specialize instead: one auxiliary
      MM0 theorem per distinct instantiation (abstracting the surrounding variables it mentions).
      Also open: `IsTGUniverse` (its fourth clause quantifies over Lean functions `V → V`; it
      needs a bridge to `tg.mm0`'s set-level `weqnt`). `Graphs` and `Pt` lower 21 of 26 theorems
      today, pending these.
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
- [ ] The same for `ConLeche.MainTheorem` (`no_proof_of_False`): literals, projections,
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
prove sound. What was built for it stays in `mm0-sanity/`: `T/lean.mm0` (generated by
`mm0-lean genmm0`, checked by our parser, mm0-rs and mm0-c), `T/lean.mmb`, and
`MM0Sanity/T.lean`. A T-based design could be revisited if the compiler's proofs turn out too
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
