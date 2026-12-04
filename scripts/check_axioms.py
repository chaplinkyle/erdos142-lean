"""Audit the output of `lake env lean scripts/AxiomCheck.lean`.

Usage: python3 scripts/check_axioms.py axioms.txt [floor_file]

Fails (exit 1) if
* any `#print axioms` result uses an axiom other than propext, Classical.choice, Quot.sound
  (in particular `sorryAx`);
* the output contains any Lean error line (`error:` or `error(<code>):`, e.g.
  `error(lean.unknownIdentifier):`);
* zero theorems were checked;
* fewer theorems were checked than the committed floor in `scripts/axiom_floor.txt`
  (or the given floor file). Raise the floor when adding theorems.
"""
import os
import re
import sys

raw = open(sys.argv[1]).read()
text = re.sub(r"\n\s+", " ", raw)
allowed = {"propext", "Classical.choice", "Quot.sound"}
deps = re.findall(r"depends on axioms: \[([^\]]*)\]", text)
bad = sorted({a.strip() for d in deps for a in d.split(",")} - allowed)
# Lean reports errors as `file:l:c: error: ...` or `file:l:c: error(code): ...`.
errors = len(re.findall(r"\berror(?:\([^)\s]*\))?:", raw))
floor_path = (sys.argv[2] if len(sys.argv) > 2 else
              os.path.join(os.path.dirname(os.path.abspath(__file__)), "axiom_floor.txt"))
floor_tokens = open(floor_path).read().split() if os.path.exists(floor_path) else []
floor = int(floor_tokens[0]) if floor_tokens else 1
n = len(deps)
print(f"{n} theorems checked (floor {floor}); disallowed axioms: {bad or 'none'}; "
      f"errors: {errors}")
problems = []
if bad:
    problems.append(f"disallowed axioms {bad}")
if errors:
    problems.append(f"{errors} Lean error line(s)")
if n == 0:
    problems.append("zero theorems checked")
if n < floor:
    problems.append(f"theorem count {n} below floor {floor}")
if problems:
    print("FAIL: " + "; ".join(problems))
    sys.exit(1)
print("OK")
