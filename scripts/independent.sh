#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake env leanexport Solution -- Gap.separation Gap.rigidity Binary.upper \
  Gap.valid_iff Gap.card_Q Gap.familyBound >"$out"
lake env lean4lean --import "$out"
echo "Lean4Lean accepted the export for the three compared statements and three bridge lemmas."
