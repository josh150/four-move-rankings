#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake build
lake env python3 scripts/audit.py
lake env lean --run verification/Replay.lean
python3 -B scripts/test_gap.py | diff -u verification/replay.txt -
echo "Finite replay matched."
