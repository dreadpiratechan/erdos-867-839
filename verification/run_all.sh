#!/usr/bin/env bash
# End-to-end verification script for the Erdős #867 & #839 standalone release.
# Usage:
#   bash verification/run_all.sh
# Optional env vars:
#   LEAN_NUM_THREADS=1         (default 1; F1..F3 each peak ~6.6-7.1 GB RAM)
#   FETCH_CACHE=1              (run `lake exe cache get` before building Mathlib deps)
#   LEAN4CHECKER=/path/to/bin  (if set, run lean4checker replay on Erdos867839)
#   PYTHON=python3             (default python3, fallback python)
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

PYTHON="${PYTHON:-$(command -v python3 || command -v python)}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONIOENCODING=utf-8

echo "=== [1/7] Manifest check (if present) ==="
if [[ -f MANIFEST.sha256 ]]; then
  "$PYTHON" verification/make_manifest.py --check --skip-logs
else
  echo "MANIFEST.sha256 not present; skipping."
fi

echo "=== [2/7] Static Lean source scan ==="
"$PYTHON" verification/source_scan.py

echo "=== [3/7] Clean-room Python verifier (c15d + regression + oracles) ==="
"$PYTHON" computation/verify_independent.py computation/data/construction_G120_Q144_c15d.json \
  --expect 166379/302400 --build-scales 1 2 --window-scales 4 10
"$PYTHON" computation/verify_independent.py computation/data/construction_G420_Q24_c53.json \
  --expect 13837/25200 --build-scales 1 --skip-controls
"$PYTHON" computation/verify_independent.py computation/data/oracle_freud_G72_Q12.json \
  --expect 19/36 --build-scales 1 --skip-controls
"$PYTHON" computation/verify_independent.py computation/data/oracle_model_G240_Q24.json \
  --expect 13/24 --build-scales 1 --skip-controls

echo "=== [4/7] Independent Rust verifier (verify_csf) ==="
if command -v cargo >/dev/null 2>&1; then
  (cd computation/verify_csf && cargo build --release)
  computation/verify_csf/target/release/csf computation/data/construction_G120_Q144_c15d.json 420
  computation/verify_csf/target/release/csf computation/data/construction_G120_Q144_c15d.json 2520
else
  echo "cargo not found; skipping Rust verifier."
fi

echo "=== [5/7] Lean 4.27.0 build (strict lakefile, no warn.sorry=false) ==="
cd "$ROOT/lean"
if [[ "${FETCH_CACHE:-0}" == "1" ]]; then
  lake exe cache get
fi
for mod in \
  Erdos.Proofs.P0867 \
  Erdos.Proofs.P0867Gen \
  Erdos.Proofs.P0867Upper \
  Erdos.Proofs.P0867Q144dTab \
  Erdos.Proofs.P0867Q144dF1 \
  Erdos.Proofs.P0867Q144dF2 \
  Erdos.Proofs.P0867Q144dF3 \
  Erdos.Proofs.P0867Q144d \
  Erdos.Proofs.P0839 \
  Erdos.Proofs.P0839Gen \
  Erdos.Proofs.P0839Upper \
  Erdos.Proofs.P0839Q144d \
  Erdos867839; do
  echo "  building $mod ..."
  lake build "$mod"
done

echo "=== [6/7] Axiom audit & upstream pin ==="
lake env lean ../verification/AxiomAudit.lean
lake env lean ../verification/generated/UpstreamPin.lean

if [[ -n "${LEAN4CHECKER:-}" && -x "$LEAN4CHECKER" ]]; then
  echo "=== [7/7] lean4checker kernel replay (all 12 proof modules + Erdos867839) ==="
  for mod in \
    Erdos.Proofs.P0867 \
    Erdos.Proofs.P0867Gen \
    Erdos.Proofs.P0867Upper \
    Erdos.Proofs.P0867Q144dTab \
    Erdos.Proofs.P0867Q144dF1 \
    Erdos.Proofs.P0867Q144dF2 \
    Erdos.Proofs.P0867Q144dF3 \
    Erdos.Proofs.P0867Q144d \
    Erdos.Proofs.P0839 \
    Erdos.Proofs.P0839Gen \
    Erdos.Proofs.P0839Upper \
    Erdos.Proofs.P0839Q144d \
    Erdos867839; do
    echo "  lean4checker $mod ..."
    lake env "$LEAN4CHECKER" "$mod"
  done
else
  echo "=== [7/7] lean4checker skipped (set LEAN4CHECKER=/path/to/lean4checker) ==="
fi

cd "$ROOT"
echo "=== Numeric cross-check ==="
"$PYTHON" verification/number_checks.py
echo "RESULT: PASS"
