#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export LEAN_NUM_THREADS=1
python3 "$ROOT/verification/source_scan.py"
cd "$ROOT/lean"
lake build Erdos867839v4
lake env lean "$ROOT/verification/AxiomAudit.lean"
lake env lean "$ROOT/verification/UpstreamPin.lean"
python3 "$ROOT/computation/independent_verifier.py" "$ROOT/computation/data/tr_B5_left_FREE.json"
python3 "$ROOT/computation/independent_verifier.py" "$ROOT/computation/data/sp29_tr_b0_b2l.json"
python3 "$ROOT/verification/make_manifest.py" --check
echo "ALL CHECKS PASSED"
