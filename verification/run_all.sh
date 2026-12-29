#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

echo "=== 1. Static source scan ==="
python3 "$ROOT/verification/source_scan.py"

echo "=== 2. Clean-room exact rational checks ==="
python3 "$ROOT/computation/exact_eval.py" --selftest
python3 "$ROOT/computation/verify_interval.py" "$ROOT/computation/data/tr_166729_302400.json"
python3 "$ROOT/computation/verify_interval.py" "$ROOT/computation/data/c15d_min.json"
python3 "$ROOT/computation/verify_interval.py" "$ROOT/computation/data/sp29_144_238979_435456.json"
python3 "$ROOT/computation/verify_interval.py" "$ROOT/computation/data/openmid_443549_806400.json"
python3 "$ROOT/computation/verify_interval.py" "$ROOT/computation/data/d736_126353_230400.json"
python3 "$ROOT/computation/verify_interval.py" "$ROOT/computation/data/cak243_529841_967680.json"

echo "=== 3. First-principles Karp LP reproduction & finite error term ==="
python3 "$ROOT/computation/build_triple_resonance.py"
python3 "$ROOT/computation/tight_error.py" "$ROOT/computation/data/tr_166729_302400.json"

echo "=== 4. Lean 4.27.0 build, AxiomAudit, UpstreamPin ==="
cd "$ROOT/lean"
if [[ "${FETCH_CACHE:-0}" == "1" ]]; then
  lake exe cache get
fi
lake build Erdos867839v3
lake env lean "$ROOT/verification/AxiomAudit.lean"
lake env lean "$ROOT/verification/UpstreamPin.lean"

if [[ -n "${LEAN4CHECKER:-}" ]]; then
  echo "=== 5. lean4checker replay (all 8 modules) ==="
  for m in \
    Erdos.Proofs.IntervalCert \
    Erdos.Proofs.IntervalDefs \
    Erdos.Proofs.IntervalCSF \
    Erdos.Proofs.TrV3Data \
    Erdos.Proofs.TrV3Tight \
    Erdos.Proofs.IntervalSCF \
    Erdos.Proofs.TrV3Tight839 \
    Erdos867839v3; do
    echo "--- checking $m ---"
    lake env "$LEAN4CHECKER" "$m"
  done
fi

echo "RESULT: PASS"
