#!/bin/sh
# Check actual production Prop/proof values and their MM0 bridge proofs.
# Uses separate fresh artifacts so it cannot overwrite the full lowering run.
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
cd "$here"
rs=${MM0_RS:-$root/mm0-rs/target/release/mm0-rs.exe}
out=settheory/build/prop-boundary
mkdir -p "$out"
rm -f "$out/prop-values.mmb" "$out/verify.log"
if ! lake build lower >"$out/build.log" 2>&1; then
  echo "Prop boundary build failed: $out/build.log"
  exit 1
fi
if ! LOWER_PROP_VALUE_EMIT=1 lake env lean tests/PropBoundary.lean >"$out/body.mm1" 2>"$out/lean.log"; then
  echo "Prop boundary regression failed: $out/body.mm1 and $out/lean.log"
  exit 1
fi
stage="$out/lf"
rm -rf "$stage"
mkdir -p "$stage/settheory/build" "$stage/examples"
for f in settheory/bridge.mm1 settheory/recursors.mm1 settheory/fields.mm1 settheory/zfbase.mm1 settheory/tg.mm0; do
  tr -d '\r' < "$f" > "$stage/$f"
done
tr -d '\r' < "$root/examples/set.mm0" > "$stage/examples/set.mm0"
sed -i 's|import "../../examples/set.mm0"|import "../examples/set.mm0"|' "$stage/settheory/tg.mm0"
mm1="$stage/settheory/build/prop-values.mm1"
printf 'import "../bridge.mm1";\n' > "$mm1"
# Lean's run_cmd captures IO.eprintln status output into its message stream.
# Remove only emitter progress lines; genuine diagnostics must still fail.
sed '/^try  /d; /^ok   /d; /^hand /d' "$out/body.mm1" | tr -d '\r' >> "$mm1"
if ! "$rs" compile "$mm1" "$out/prop-values.mmb" >"$out/mm0-rs.log" 2>&1; then
  echo "Prop boundary compilation failed: $out/mm0-rs.log"
  exit 1
fi
if ! "$root/mm0-lean4/.lake/build/bin/mm0-lean" verify "$stage/settheory/tg.mm0" "$out/prop-values.mmb" >"$out/verify.log" 2>&1; then
  echo "Prop boundary verification failed: $out/verify.log"
  exit 1
fi
cat "$out/verify.log"
