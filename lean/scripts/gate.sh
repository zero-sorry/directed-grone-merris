#!/usr/bin/env bash
# Standalone Lean 4 verification gate for the DirectedGroneMerris library.
# Exit 0 only if all four stages pass:
#   1. source hygiene and style (scripts/style_check.py): no sorry, admit, axiom, native_decide,
#      unsafe, set_option, nolint or bare `import Mathlib`; at most 200 code lines per declaration
#      and 10,000 per file;
#   2. every module builds with warnings treated as errors (`lake build --wfail`);
#   3. every non-internal theorem, definition, axiom and opaque declaration of the library (private
#      declarations included) depends only on [propext, Classical.choice, Quot.sound], and at least
#      one declaration is inspected (scripts/AxiomAudit.lean);
#   4. leanchecker replays every compiled module of the library in a fresh kernel process.
# Usage: bash scripts/gate.sh   (from lean/) or bash lean/scripts/gate.sh
set -euo pipefail
cd "$(dirname "$0")/.."

mapfile -t MODS < <(find DirectedGroneMerris -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | sort)
echo "== toolchain: $(cat lean-toolchain)"
echo "== modules: DirectedGroneMerris ${MODS[*]}"

echo "== [1/4] source hygiene and style"
python3 -I -B scripts/style_check.py

echo "== [2/4] lake build --wfail"
lake build --wfail DirectedGroneMerris "${MODS[@]}"

echo "== [3/4] axiom audit"
GEN=.lake/gate/AxiomAudit.lean
mkdir -p "$(dirname "$GEN")"
{ for m in "${MODS[@]}"; do echo "import $m"; done; cat scripts/AxiomAudit.lean; } > "$GEN"
lake env lean "$GEN"

echo "== [4/4] fresh-kernel replay (leanchecker)"
lake env leanchecker DirectedGroneMerris "${MODS[@]}"

echo "GATE: PASS"
