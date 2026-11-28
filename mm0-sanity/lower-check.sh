#!/bin/sh
# Lower con-leche modules, compile the result with mm0-rs and verify it
# against settheory/tg.mm0 (Plan.md, L3). Output: settheory/build/lowered.mm1.
#
#   sh lower-check.sh MODULE…        e.g. ConLeche.SetTheory.Derive.Empty
set -e
here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/.." && pwd)
rs=${MM0_RS:-$root/mm0-rs/target/release/mm0-rs.exe}
cd "$here" && lake build lower >/dev/null
out=settheory/build/lowered.mm1; mkdir -p settheory/build
echo 'import "../bridge.mm1";' > $out
# one run, so each definition is lowered (and declared) once
lake exe lower mod "$@" 2>settheory/build/lower.log | grep -v '^\(try\|ok\|FAIL\|hand\|gen\|warning\|⚠\|✔\|Hint\|Note\)' | sed -n '/^theorem\|^local def\|^@_/,$p' >> $out || true
grep -E '^(FAIL|ConLeche)' settheory/build/lower.log | cut -c1-200
"$rs" compile $out settheory/build/lowered.mmb 2>&1 | sed 's/\x1b\[[0-9;]*m//g' | grep -E '^error' -A4 | head -30 || true
"$root/mm0-lean4/.lake/build/bin/mm0-lean" verify settheory/tg.mm0 settheory/build/lowered.mmb
