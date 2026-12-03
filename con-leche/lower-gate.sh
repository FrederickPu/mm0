#!/bin/sh
# Deterministic gate for proof lowering. Exit 0 only when every module in
# lower-modules.txt has lowered with 0 failed, mm0-rs printed no error, and
# mm0-lean printed "verified". Anything else is exit 1.
#
#   sh lower-gate.sh
#
# Iterate by changing the compiler or the bridge, then running this again.
# Stop only on "GATE PASS". Status: settheory/build/gate.txt
set -e
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
mkdir -p settheory/build
mods=$(grep -v '^#' lower-modules.txt | grep -v '^$' | tr '\n' ' ')
check_status=0
sh lower-check.sh $mods >settheory/build/gate-run.log 2>&1 || check_status=$?
sed 's/\x1b\[[0-9;]*m//g' settheory/build/gate-run.log >settheory/build/gate-run.clean
log=settheory/build/gate-run.clean
fail=0
: >settheory/build/gate.txt
if [ "$check_status" -ne 0 ]; then
  echo "FAIL lowering pipeline exit $check_status" | tee -a settheory/build/gate.txt
  fail=1
fi
if lake env lean tests/UnsupportedDataBoundary.lean >settheory/build/unsupported-data-boundary.log 2>&1; then
  echo "ok   generic unsupported-data boundary; direct Prop transport retained" | tee -a settheory/build/gate.txt
else
  echo "FAIL unsupported-data boundary (see unsupported-data-boundary.log)" | tee -a settheory/build/gate.txt
  fail=1
fi
if sh prop-boundary-check.sh >settheory/build/prop-boundary.log 2>&1; then
  echo "ok   computed Prop values and source-model boundary: MM0-verified" | tee -a settheory/build/gate.txt
else
  echo "FAIL Prop value boundary (see prop-boundary.log)" | tee -a settheory/build/gate.txt
  fail=1
fi
if sh semantic-boundary-check.sh recursion >settheory/build/data-rec-boundary.log 2>&1; then
  echo "ok   generic finite-trace recursion and source equations: MM0-verified" | tee -a settheory/build/gate.txt
else
  echo "FAIL data recursion boundary (see data-rec-boundary.log)" | tee -a settheory/build/gate.txt
  fail=1
fi
if sh semantic-boundary-check.sh model >settheory/build/model-boundary.log 2>&1; then
  echo "ok   conditional source-model field contracts: MM0-verified" | tee -a settheory/build/gate.txt
else
  echo "FAIL source-model field boundary (see model-boundary.log)" | tee -a settheory/build/gate.txt
  fail=1
fi
if sh semantic-boundary-check.sh finite >settheory/build/finite-data-boundary.log 2>&1; then
  echo "ok   source-backed finite data carriers, constructors, and elimination: MM0-verified" | tee -a settheory/build/gate.txt
else
  echo "FAIL finite data boundary (see finite-data-boundary.log)" | tee -a settheory/build/gate.txt
  fail=1
fi
for boundary in reflexivity conversion; do
  if sh semantic-boundary-check.sh "$boundary" >"settheory/build/$boundary-boundary.log" 2>&1; then
    echo "ok   source $boundary boundary: MM0-verified" | tee -a settheory/build/gate.txt
  else
    echo "FAIL source $boundary boundary (see $boundary-boundary.log)" | tee -a settheory/build/gate.txt
    fail=1
  fi
done
for m in $mods; do
  line=$(awk -v m="$m" '$1 == m ":" { print }' "$log")
  if [ -z "$line" ]; then
    echo "MISSING $m" | tee -a settheory/build/gate.txt
    fail=1
  elif ! printf '%s\n' "$line" | awk '$3 != "lowered," || $4 != "0" || $5 != "failed" || NF != 5 { bad=1 } END { exit !(NR == 1 && !bad) }'; then
    echo "FAIL $line" | tee -a settheory/build/gate.txt
    fail=1
  else
    echo "ok   $line" | tee -a settheory/build/gate.txt
  fi
done
sed 's/\x1b\[[0-9;]*m//g' settheory/build/mm0-rs.log >settheory/build/mm0-rs.clean
if grep -q '^error' settheory/build/mm0-rs.clean; then
  echo "FAIL mm0-rs errors:" | tee -a settheory/build/gate.txt
  grep '^error' settheory/build/mm0-rs.clean | head -20 | tee -a settheory/build/gate.txt
  fail=1
else
  echo "ok   mm0-rs: no error" | tee -a settheory/build/gate.txt
fi
if ! sh lower-def-gate.sh >>settheory/build/gate.txt; then
  fail=1
fi
if grep -q '^settheory/build/lowered.mmb: verified (' settheory/build/verify.log &&
    awk -F '\t' '$1 == "verify" && $2 == "0" {ok=1} END {exit !ok}' settheory/build/status.tsv; then
  echo "ok   $(cat settheory/build/verify.log)" | tee -a settheory/build/gate.txt
else
  echo "FAIL not verified" | tee -a settheory/build/gate.txt
  fail=1
fi
if [ "$fail" = 0 ]; then
  echo "GATE PASS" | tee -a settheory/build/gate.txt
  exit 0
fi
echo "GATE FAIL" | tee -a settheory/build/gate.txt
exit 1
