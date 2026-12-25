#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

mkdir -p logs
lake build 2>&1 | tee logs/build.log
logs=(logs/build.log)
for check in checks/Main Audit checks/MainDeps checks/BandProofDeps checks/Native checks/OriginalInformation; do
  log="logs/${check##*/}.log"
  lake env lean "$check.lean" 2>&1 | tee "$log"
  logs+=("$log")
done
if grep -E '(^|: )(warning|error):' "${logs[@]}"; then
  exit 1
fi
python3 checks/check_axioms.py
echo 'Build and checks passed without warnings.'
