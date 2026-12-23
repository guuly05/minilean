#!/usr/bin/env bash
set -euo pipefail

for example in examples/*.ml examples/*.mlean; do
  [[ -f "$example" ]] || continue
  lake exe minilean "$example"
done

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
printf '%s\n' 'theorem rejected : P0 := hyp(P0)' > "$scratch/rejected.mlean"
if lake exe minilean "$scratch/rejected.mlean" > "$scratch/output" 2>&1; then
  echo 'Expected the invalid proof to be rejected' >&2
  exit 1
fi
grep -q 'Missing assumption P0' "$scratch/output"

printf '%s\n' '  theorem broken : P0 → := intro P0 => hyp(P0)' > "$scratch/broken.mlean"
if lake exe minilean "$scratch/broken.mlean" > "$scratch/output" 2>&1; then
  echo 'Expected the invalid syntax to be rejected' >&2
  exit 1
fi
grep -q 'broken.mlean:1:' "$scratch/output"
grep -q '^ *\^' "$scratch/output"
