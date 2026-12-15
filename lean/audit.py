"""Require a successful build and the standard axiom report for each requested result."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
source = root / "Sortition.lean"
names = re.findall(r"^#print axioms (\S+)", source.read_text(), re.M)
log = (root / "build.log").read_text()
if "Build completed successfully" not in log or re.search(r"(?im)^(warning|error):", log):
    raise SystemExit("Check the Lean diagnostics.")
for p in [source, *sorted((root / "Sortition").glob("*.lean"))]:
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", p.read_text()):
        raise SystemExit(f"Disallowed token in {p.name}")
allowed = {"propext", "Quot.sound", "Classical.choice"}
if len(names) < 15:
    raise SystemExit("Missing audit requests")
for name in names:
    line = next((s for s in log.splitlines() if f"'{name}' " in s), "")
    if line.endswith("does not depend on any axioms"):
        continue
    m = re.search(r"depends on axioms: \[(.+)\]$", line)
    if not m or set(m[1].split(", ")) - allowed:
        raise SystemExit(f"Missing or unexpected axiom report for {name}")
print(f"PASS: {len(names)} declarations, standard axioms only")
