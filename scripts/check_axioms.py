"""Fail unless every `#print axioms` result uses only propext, Classical.choice, Quot.sound.
Usage: python3 scripts/check_axioms.py axioms.txt"""
import re, sys
text = re.sub(r"\n\s+", " ", open(sys.argv[1]).read())
allowed = {"propext", "Classical.choice", "Quot.sound"}
deps = re.findall(r"depends on axioms: \[([^\]]*)\]", text)
bad = sorted({a.strip() for d in deps for a in d.split(",")} - allowed)
errors = text.count("error:")
print(f"{len(deps)} theorems checked; disallowed axioms: {bad or 'none'}; errors: {errors}")
sys.exit(1 if bad or errors or not deps else 0)
