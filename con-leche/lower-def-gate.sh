#!/bin/sh
# Definition audit. Owned by the orchestrator. These syntactic checks do not
# establish semantic fidelity. Fail closed until that correspondence is checked.
#
# Cheats this rejects:
#   - a hand-written dc_/dw_ in the bridge (a lookalike, not the lowered body)
#   - a hand-ported theorem other than empty_exists
#   - an emitted local def with an empty body
#   - the same definition name emitted twice
set -e
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
fail=0
out=settheory/build/def-gate.txt
mkdir -p settheory/build
: >"$out"
# This certificate covers the graph/function interpretation used by wtgu.
# General compiler-definition fidelity remains a separate obligation below.
if lake build Semantic.TGTheory Semantic.RecursionFidelity >settheory/build/fidelity-build.log 2>&1; then
  echo "ok   Lean-checked universe correspondence" | tee -a "$out"
else
  echo "FAIL universe correspondence build (see fidelity-build.log)" | tee -a "$out"
  fail=1
fi
if lake env lean tests/RecursionFidelity.lean >settheory/build/recursion-fidelity.log 2>&1; then
  echo "ok   actual finite-trace definitions agree with source recursion; mutations rejected" | tee -a "$out"
else
  echo "FAIL recursion correspondence (see recursion-fidelity.log)" | tee -a "$out"
  fail=1
fi
if grep -E 'local def d[cw]_' settheory/bridge.mm1 >/dev/null; then
  echo "FAIL hand-written dc_/dw_ in bridge.mm1" | tee -a "$out"
  fail=1
else
  echo "ok   bridge has no hand-written dc_/dw_" | tee -a "$out"
fi
if ! grep -q 'def handPorted : List Name := \[`ConLeche.SetTheory.empty_exists\]' Compiler/Proof.lean; then
  echo "FAIL handPorted is not only empty_exists" | tee -a "$out"
  fail=1
else
  echo "ok   handPorted is only empty_exists" | tee -a "$out"
fi
mm1=settheory/build/lowered.mm1
if [ -f "$mm1" ]; then
  dups=$(sed -n 's/.*local def \(d[cw]_[A-Za-z0-9_]*\).*/\1/p' "$mm1" | sort | uniq -d)
  if [ -n "$dups" ]; then
    echo "FAIL duplicate definitions: $dups" | tee -a "$out"
    fail=1
  else
    n=$(grep -c -E 'local def d[cw]_' "$mm1" || true)
    echo "ok   $n compiler definitions, no duplicates" | tee -a "$out"
  fi
  if grep -E 'local def d[cw]_.*=' "$mm1" | grep -E '\$[[:space:]]*\$' >/dev/null; then
    echo "FAIL empty definition body" | tee -a "$out"
    fail=1
  fi
else
  echo "FAIL no lowered.mm1 to audit" | tee -a "$out"
  fail=1
fi
# Do not confuse passing the audit above with a proof that the emitted MM0
# definitions denote their source Lean definitions. In particular, wtgu/weqnt
# need the checked function/graph correspondence, not merely a name mapping.
echo "FAIL semantic definition fidelity is not yet certified" | tee -a "$out"
fail=1
if [ "$fail" = 0 ]; then
  echo "DEF PASS" | tee -a "$out"
  exit 0
fi
echo "DEF FAIL" | tee -a "$out"
exit 1
