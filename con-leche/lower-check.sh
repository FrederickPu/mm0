#!/bin/sh
# Lower con-leche modules, compile the result with mm0-rs and verify it
# against settheory/tg.mm0 (Plan.md, L3). Output: settheory/build/lowered.mm1.
#
#   sh lower-check.sh MODULE…        e.g. ConLeche.SetTheory.Derive.Empty
set -e
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/.." && pwd)
rs=${MM0_RS:-$root/mm0-rs/target/release/mm0-rs.exe}
cd "$here"
out=settheory/build/lowered.mm1; mkdir -p settheory/build
rm -f settheory/build/lowered.mmb
: >settheory/build/status.tsv
: >settheory/build/mm0-rs.log
: >settheory/build/verify.log
build_status=0
lake build lower >settheory/build/build.log 2>&1 || build_status=$?
printf 'build\t%s\n' "$build_status" >>settheory/build/status.tsv
if [ "$build_status" -ne 0 ]; then
  cat settheory/build/build.log
  exit 1
fi
echo 'import "../recursion.mm1";' > $out
# one run, so each definition is lowered (and declared) once
lower_status=0
lake exe lower mod "$@" >settheory/build/lower.stdout 2>settheory/build/lower.log || lower_status=$?
printf 'lower\t%s\n' "$lower_status" >>settheory/build/status.tsv
sed -n '/^theorem\|^local def\|^@_/,$p' settheory/build/lower.stdout >> "$out"
grep -E '^(FAIL|ConLeche)' settheory/build/lower.log >settheory/build/modules.log || true
cut -c1-200 settheory/build/modules.log
# mm0-rs rejects CR. Stage LF copies; imports stay relative to this tree.
lf=settheory/build/lf
rm -rf "$lf"
mkdir -p "$lf/settheory/zfbase" "$lf/settheory/build" "$lf/examples"
for f in settheory/*.mm1 settheory/*.mm0 settheory/zfbase/*.mm1; do
  tr -d '\r' < "$f" > "$lf/$f"
done
tr -d '\r' < "$root/examples/set.mm0" > "$lf/examples/set.mm0"
# mm0-lean on Windows does not normalize `..` with backslashes
sed -i 's|import "../../examples/set.mm0"|import "../examples/set.mm0"|' "$lf/settheory/tg.mm0"
tr -d '\r' < $out > "$lf/$out"
compile_status=0
"$rs" compile "$lf/$out" "$lf/settheory/build/lowered.mmb" >settheory/build/mm0-rs.log 2>&1 || compile_status=$?
printf 'compile\t%s\n' "$compile_status" >>settheory/build/status.tsv
sed 's/\x1b\[[0-9;]*m//g' settheory/build/mm0-rs.log | grep -E '^error' -A4 | head -40 || true
verify_status=1
if [ "$compile_status" -eq 0 ] && [ -f "$lf/settheory/build/lowered.mmb" ]; then
  cp "$lf/settheory/build/lowered.mmb" settheory/build/lowered.mmb
  verify_status=0
  "$root/mm0-lean4/.lake/build/bin/mm0-lean" verify "$lf/settheory/tg.mm0" settheory/build/lowered.mmb >settheory/build/verify.log 2>&1 || verify_status=$?
  cat settheory/build/verify.log
else
  echo 'verify skipped: compilation failed or no mmb' | tee settheory/build/verify.log
fi
printf 'verify\t%s\n' "$verify_status" >>settheory/build/status.tsv
# Check exact, unique summaries for every requested module. A verified subset
# cannot compensate for failed or missing source declarations.
fail=0
for m in "$@"; do
  if ! awk -v m="$m" '$1 == m ":" { n++; if ($3 != "lowered," || $4 != "0" || $5 != "failed" || NF != 5) bad=1 } END { exit !(n == 1 && !bad) }' settheory/build/modules.log; then
    fail=1
  fi
done
if grep -q '^FAIL ' settheory/build/lower.log; then fail=1; fi
if [ "$lower_status" -ne 0 ] || [ "$compile_status" -ne 0 ] || [ "$verify_status" -ne 0 ]; then fail=1; fi
exit "$fail"
