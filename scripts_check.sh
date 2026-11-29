#!/usr/bin/env bash
# Reproduce the validation: build, axiom check, kernel replay, cheat grep.
set -euo pipefail
lake exe cache get
lake build
lake env lean AxiomCheck.lean | tee axioms_output.txt
lake env leanchecker Meshulam.Basic Meshulam.Statement && echo "leanchecker: OK"
if grep -nE "sorry|sorryAx|admit|^axiom| axiom |native_decide|decide := true|implemented_by|@\[extern|unsafe|opaque|skipKernelTC|debug\." Meshulam/*.lean; then
  echo "SUSPICIOUS TOKENS FOUND"; exit 1
else
  echo "cheat-grep: clean"
fi
