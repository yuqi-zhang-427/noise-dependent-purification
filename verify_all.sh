#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WITH_LEAN=0

for arg in "$@"; do
  case "$arg" in
    --with-lean) WITH_LEAN=1 ;;
    -h|--help)
      echo "Usage: ./verify_all.sh [--with-lean]"
      echo "  Runs numerical/statistical verification and regenerates all 7 PDF figures."
      echo "  Pass --with-lean to also compile the Lean 4 formal proofs in formal/."
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 1
      ;;
  esac
done

cd "$ROOT_DIR"
export PYTHONDONTWRITEBYTECODE=1

echo "==> Step 1/2: Running numerical & statistical verification on data/..."
python3 analysis/verify_all_results.py

echo ""
echo "==> Step 2/2: Reproducing all 7 publication figures in figures/..."
python3 analysis/reproduce_figures.py

if [[ "$WITH_LEAN" -eq 1 ]]; then
  echo ""
  echo "==> Building Lean 4 formal verification library (formal/)..."
  (cd formal && lake build)
fi

echo ""
echo "Verification completed successfully."
