# Autonomous task: get con-leche's proof lowering working end to end

The package is `con-leche/`: `Compiler/` contains the untrusted lowering code and
`Semantic/` contains the mathematical embedding, models, and independent semantic checks.
Follow the current architecture and goal in `Plan.md`. Commit only when requested.

## Goal

The untrusted compiler `con-leche/Compiler` (`lake exe lower`) lowers con-leche's Lean proofs
(`ConLeche.SetTheory.*`, `ConLeche.IsTGUniverse.*`) to MM1 over
`con-leche/settheory/bridge.mm1`. The result must compile with mm0-rs and verify with our
verified checker against the trusted `con-leche/settheory/tg.mm0`.

The end goal is the pinned con-leche main statement, `ConLeche.main_no_False` in
`ConLeche/MainTheorem.lean`, in a fixed, human-readable, manually vetted
`main_no_False.mm0`. Preserve the exact source hypotheses and conclusion.
Its definitions and statement may start as lowered
output, but the reviewed target itself is the complete proof obligation. The final gate
checks `main_no_False.mmb` against it, without a separate source-goal manifest. Once that
semantic interface is settled, compiler/proof-search hill-climbing remains untrusted.
The existing module-coverage gates below are development milestones, not that final gate.

**Success criterion:**

    cd con-leche && sh lower-check.sh ConLeche.SetTheory.Core ConLeche.SetTheory.Derive.Empty \
      ConLeche.SetTheory.Derive.Pair ConLeche.SetTheory.Derive.Sep \
      ConLeche.SetTheory.Derive.Pt ConLeche.SetTheory.Derive.Graphs

prints `0 failed` for every module, no `error` lines from mm0-rs, and ends with
`settheory/build/lowered.mmb: verified (…)`. Then add those modules to the `lower-check.sh`
call in `mm0-lean4/tests/run.sh`, run
`MM0_RS=$PWD/mm0-rs/target/release/mm0-rs.exe sh mm0-lean4/tests/run.sh` from the repo root,
and commit. After that, continue with the remaining `Derive` modules in the order of
`Plan.md` (L2, steps 4–7), as far as they go.

## Hard rules

- **The trusted base does not grow.** Do not add axioms or terms to `tg.mm0` unless there is no
   other way. If you must, give the new axiom a model in `con-leche/Semantic/TGModel.lean`
  so that `TGTheory` stays the only assumption, regenerate `TGEnv.lean`
   (`mm0-lean4/.lake/build/bin/mm0-lean lean con-leche/settheory/tg.mm0 tgEnv`, run from
  the repo root), and record why in `Plan.md`.
- Hand-written MM0 proofs go in `settheory/bridge.mm1`. A con-leche theorem may be proved
   there by hand instead of lowered: add it to `handPorted` in `Compiler/Proof.lean`, with its
  statement exactly as `lake exe lower stmt NAME` prints it.
- Generic fixes go in the compiler or the bridge, not per-theorem hacks. The user's rule:
  generic arguments belong at the MM0 level (the bridge) when that cuts output or checking
  time and states cleanly, otherwise in the compiler.
- Avoid template explosion: generic Lean theorems are lowered once as MM0 schemas and cited,
  never copied per use.
- Every Lean file keeps its module docstring. Commit messages end with
  `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.

## How the compiler works (read `Compiler/Proof.lean` first)

- A Lean term of type `V` lowers to a class: a variable `x` is `cv x`, and `SetTheory`'s
  operations are the bridge's `upc`/`unc`/`pwc`/`imgc`. `Classical.choose` lowers to
  `gch (ab x P)`, and `if` to `ifc`. `Mem` is `wcel`, and `Eq` on V is `eqs`. Term names in the
  output are peano's, not set.mm0's: `im`, `not`, `an`, `iff`, `al`, `ex`, `tru`, `eqs`.
- A proof lowers to an MM1 term proving `G -> P`, where `G` is the left-nested conjunction of
  the hypotheses in scope:
  - hypotheses are projections (`anr`, `anwl …`);
  - a λ over a hypothesis is `exp`, a λ over a set is `iald`;
  - application is `mpd`, or instantiation (`eale`, or `isset` with `eexda`/`mpi`);
  - the logical eliminators are lemmas, and rewriting is `eqv`/`eqvCong`.
- `eqv s P Q` proves `H -> (P <-> Q)` (or `==` for classes), where `s` lists substitutions
  `(x, C, proof of H -> cv x == C)`. It handles:
  - renaming bound variables (`cbvald`/`cbvexd`/`cbvabd`/`cbvimgcd`);
  - reducing substitutions (`sbStep`: `sbe`, `sbsie`, `sbid`, `sbsid`);
  - class substitution `sbc`;
  - unfolding lowered definitions.
- **Schemas.** A theorem generic in `p : V → Prop`, `f : V → V` or `P : Prop` lowers once as
  an MM0 schema:
  - `p z` is `sb z y p`, `f z` is `sbs z y F`, and an application at a compound class is
    `sbc y C p`;
  - each function schema has the hypothesis `(hF: $ (al y (isset F)) $)`;
  - users cite the schema with `(! name bounds… $ body $ … hyps)`.
- **Definitions.** con-leche's definitions become MM0 `local def`s, `dc_…` (class) or `dw_…`
  (formula), with `derive-eq` congruence `NAMEeqd`.
  - Their parameters and dummies have reserved names (`Fq…`, `Pq…`, `pq…`, `yq…`, `q…`);
    keep that, because collisions with theorem names caused many past bugs.
  - Bound parameters come first.
  - Sethood unfolds the body via the bridge's `issetqi`.
- Large subproofs become auxiliary theorems `NAME_auxK`, because MM0 allows only 55 bound
  variables per theorem.
- Each lowering picks fresh names, and an expression cache (`cacheKey`, which erases the
  proof arguments of `Classical.choose`) makes equal Lean expressions lower to equal MM0
  expressions within a theorem. Cited statements are lowered with an empty cache, so they
  match the cited declaration.

## Known open problems (start here)

1. **Five lowered theorems fail in mm0-rs with `?a: {nat}`** (an unassigned bound
   metavariable; `?a` is just the theorem's first metavariable). They are in
   `Derive.Graphs`/`Pt`, e.g. `cl_app_mem_of_mem_piSet_aux0` and `cl_graph_mem_piSet`.
   - mm0-rs reports it only at the theorem's name. Replacing a big subterm with `_` hides it,
     but only because elaboration then stops, so that isn't a localizer.
   - Each piece compiled fine in isolation, and declaring all proof names as dummies
     (`{.x …: nat}`) didn't help.
   - **First build a localizer.** Add a debug mode to the compiler that emits every
     subproof above some size as its own small theorem (statement `G -> P`, as the
     auxiliary-theorem extraction already does), so mm0-rs names the exact failing step.
   - Suspects: a lemma with a bound binder emitted without `!!` naming it; a `(! name …)`
     citation (`!` requires every argument explicitly); a congruence lemma for a definition
     with bound parameters (`derive-eq`'s binder order is `(G) {x} …`, and a wrong order is a
     known failure mode).
2. **`IsTGUniverse` (5 theorems):** its fourth clause quantifies over Lean functions
   (`∃ f : V → V`, via `Equinumerous`), which doesn't lower first-order.
   - Lower `IsTGUniverse Mem u` to `tg.mm0`'s `wtgu u`, with the bijection as a set of pairs
     (`weqnt`).
   - Prove in the bridge, by hand, that con-leche's clauses follow; `Semantic/TGTheory.lean`
     (`eqnt_of`) does the same in Lean and shows the argument: replacement gives the graph of
     the function.
   - Or hand-port the five theorems if that is simpler.
3. **The two remaining `Graphs` failures:** read them in `settheory/build/lower.log`. Its
   `FAIL` lines show the start and the end of each message; the end is the root cause.

## Working method

- **Loop:** `sh lower-check.sh …` (about 10 s). Lowering failures are in
  `settheory/build/lower.log`; mm0-rs errors print to the terminal. For detail:
  `../mm0-rs/target/release/mm0-rs.exe compile settheory/build/lowered.mm1 2>&1 | sed 's/\x1b\[[0-9;]*m//g' | grep -A8 '^error'`.
- **One theorem:** `lake exe lower thm ConLeche.SetTheory.NAME`.
- **A lemma's exact binder order** (for `!` calls): put
  `do { (display (get-decl (quote NAME))) };` at the end of a probe `.mm1` that imports
  the file.
- **Lemma names and signatures:** `grep -n "^theorem NAME" settheory/zfbase.mm1` (peano's
  logic library, which follows peano's conventions; check before assuming an argument
  order).
- **Pitfalls hit before:**
  - `mpbid`/`mpbird` take the equivalence first;
  - `ax_mp` takes the major premise first;
  - lemmas from `derive-eq` need `(G)` first;
  - MM0 counts even *bound* occurrences for distinct-variable conditions, so a context `G`
    must never mention a variable that a lemma generalizes or renames;
  - `!` does not create dummies, `!!` does;
  - shell quoting through perl and sed has eaten `\` and `{` many times, so use the Edit tool
    for edits containing those.
- If a check takes much longer than 10 seconds, something is exponential, usually `eqv`
  backtracking or a scan over large proof text. Fix that before continuing.
- Keep `Plan.md` (L2/L3) current: what lowers, what is hand-ported, what is open.
