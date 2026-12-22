#!/usr/bin/env bash
# Run in formal/ after lake build FiniteCore, using Lean 4.36.0.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
python3 -B verify.py 2>&1 | tee logs/axioms-and-controls.txt
leanchecker -v --fresh FiniteCore 2>&1 | tee logs/kernel.txt
grep -Fxq 'replaying FiniteCore with --fresh' logs/kernel.txt
echo 'Kernel replay completed for the finite lemmas.'
