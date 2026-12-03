#!/bin/sh
# Regression tests for mm0-lean4. Run from anywhere.
#
#   tests/run.sh             fixed verdicts (tests/expected.txt), generated
#                            files up to date, checked-in .mmb files verified
#   tests/run.sh fuzz [N]    also: .mmb files built by mm0-rs verified by the
#                            Lean checker, and N fuzzed mutants (default 300)
#                            against mm0-rs and mm0-c
#
# The fuzz step needs MM0_RS and MM0_C (paths to the mm0-rs and mm0-c
# binaries), or mm0-rs / mm0-c on PATH.
#
# MM0_LEAN_INTERP=1 runs mm0-lean through Lean's interpreter instead of the
# built executable, for machines whose policy blocks freshly built binaries.
# (mm0-fuzz is always the built executable.)
set -e
mode=$1; count=$2
here=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$here/.." && pwd)
cd "$here" && lake build >/dev/null
bin="$here/.lake/build/bin"
cd "$root"
mm0lean() {
  if [ -n "$MM0_LEAN_INTERP" ]; then lake --dir "$here" env lean --run "$here/Main.lean" "$@"
  else "$bin/mm0-lean" "$@"; fi
}
grep -v '^#' "$here/tests/expected.txt" | while read -r want file rest; do
  [ -z "$file" ] && continue
  if mm0lean check "$file" >/dev/null 2>&1; then got=accept; else got=reject; fi
  if [ "$got" != "$want" ]; then echo "FAIL $file: expected $want, got $got"; echo x >> /tmp/mm0-lean-fail.$$; fi
done
if [ -f /tmp/mm0-lean-fail.$$ ]; then rm -f /tmp/mm0-lean-fail.$$; echo "fixed verdicts: FAILED"; exit 1; fi
echo "fixed verdicts: ok"

# Generated Lean files must match what the parser and the .mmb reader produce
# today.
gen_ok=1
if ! mm0lean lean examples/set.mm0 setEnv | cmp -s - mm0-lean4/MM0Examples/SetEnv.lean; then
  echo "FAIL MM0Examples/SetEnv.lean is out of date: regenerate with"
  echo "  mm0-lean lean examples/set.mm0 setEnv > mm0-lean4/MM0Examples/SetEnv.lean"
  gen_ok=0
fi
if ! mm0lean leanproof examples/set.mm0 mm0-lean4/tests/mmb/set.mmb setEnv MM0Examples.SetEnv setProved |
    cmp -s - mm0-lean4/MM0Examples/SetProof.lean; then
  echo "FAIL MM0Examples/SetProof.lean is out of date: regenerate with"
  echo "  mm0-lean leanproof examples/set.mm0 mm0-lean4/tests/mmb/set.mmb setEnv MM0Examples.SetEnv setProved > mm0-lean4/MM0Examples/SetProof.lean"
  gen_ok=0
fi
# T, the theory of the con-leche sanity check (con-leche/T)
tmm0=$(mktemp)
{ sed -n '1,6p' con-leche/T/lean.mm0; mm0lean genmm0 examples/lean.mm1 con-leche/T/lean.mmb; } > "$tmm0"
if ! cmp -s "$tmm0" con-leche/T/lean.mm0; then
  echo "FAIL con-leche/T/lean.mm0 is out of date: regenerate with mm0-lean genmm0 (see its header)"
  gen_ok=0
fi
if ! mm0lean lean con-leche/T/lean.mm0 T | cmp -s - con-leche/Semantic/T.lean; then
  echo "FAIL con-leche/Semantic/T.lean is out of date: regenerate with"
  echo "  mm0-lean lean con-leche/T/lean.mm0 T > con-leche/Semantic/T.lean"
  gen_ok=0
fi
if ! mm0lean lean con-leche/settheory/tg.mm0 tgEnv | cmp -s - con-leche/Semantic/TGEnv.lean; then
  echo "FAIL con-leche/Semantic/TGEnv.lean is out of date: regenerate with"
  echo "  mm0-lean lean con-leche/settheory/tg.mm0 tgEnv > con-leche/Semantic/TGEnv.lean"
  gen_ok=0
fi
if ! sh con-leche/settheory/gen-zfbase.sh | cmp -s - con-leche/settheory/zfbase.mm1; then
  echo "FAIL con-leche/settheory/zfbase.mm1 is out of date: regenerate with"
  echo "  sh con-leche/settheory/gen-zfbase.sh > con-leche/settheory/zfbase.mm1"
  gen_ok=0
fi
[ $gen_ok = 1 ] || exit 1
echo "generated files: ok"

mm0lean verify examples/set.mm0 mm0-lean4/tests/mmb/set.mmb
mm0lean verify con-leche/T/lean.mm0 con-leche/T/lean.mmb

# The set-theory library: MM1 sources compiled by mm0-rs (the .mmb files are
# build artifacts, not checked in), verified against the trusted tg.mm0.
rs=${MM0_RS:-mm0-rs}; c=${MM0_C:-mm0-c}
if command -v "$rs" >/dev/null 2>&1; then
  mkdir -p con-leche/settheory/build
  for f in zfbase fields recursors bridge; do
    "$rs" compile con-leche/settheory/$f.mm1 con-leche/settheory/build/$f.mmb >/dev/null
    mm0lean verify con-leche/settheory/tg.mm0 con-leche/settheory/build/$f.mmb
  done
  # con-leche lowered (Plan.md, L3): the modules the compiler handles so far
  MM0_RS="$rs" sh con-leche/lower-check.sh ConLeche.SetTheory.Core ConLeche.SetTheory.Derive.Empty ConLeche.SetTheory.Derive.Pair ConLeche.SetTheory.Derive.Sep ConLeche.SetTheory.Derive.Pt ConLeche.SetTheory.Derive.Graphs
  MM0_RS="$rs" sh con-leche/prop-boundary-check.sh
  MM0_RS="$rs" sh con-leche/semantic-boundary-check.sh recursion
  MM0_RS="$rs" sh con-leche/semantic-boundary-check.sh model
  MM0_RS="$rs" sh con-leche/semantic-boundary-check.sh finite
  MM0_RS="$rs" sh con-leche/semantic-boundary-check.sh reflexivity
  MM0_RS="$rs" sh con-leche/semantic-boundary-check.sh conversion
  (cd "$root/con-leche" && lake env lean tests/RecursionFidelity.lean)
else
  echo "skipped: settheory library (no mm0-rs; set MM0_RS)"
fi

[ "$mode" = fuzz ] || exit 0
work=$(mktemp -d)
seeds=""
for b in peano hol set; do
  "$rs" compile "examples/$b.mm1" "$work/$b.mmb" >/dev/null
  mm0lean verify "examples/$b.mm0" "$work/$b.mmb"
  seeds="$seeds examples/$b.mm0=$work/$b.mmb"
done
for m in tests/mm0_mmu/pass/*.mm0; do
  n=$(basename "${m%.mm0}")
  "$rs" compile "${m%.mm0}.mmu" "$work/t-$n.mmb" >/dev/null
  mm0lean verify "$m" "$work/t-$n.mmb"
  seeds="$seeds $m=$work/t-$n.mmb"
done
"$bin/mm0-fuzz" --iters "${count:-300}" --seed "${FUZZ_SEED:-1}" --out "$work/out" \
  --rs "$rs" --c "$c" $seeds
