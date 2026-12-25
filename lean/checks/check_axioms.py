"""Validate the current Lean audit without relying on a previous build."""

from pathlib import Path
import re

expected = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
allowed = {"propext", "Classical.choice", "Quot.sound"}
report = Path("logs/Audit.log").read_text()
seen = []
for entry in re.split(r"(?=^')", report, flags=re.M):
    if not entry.strip():
        continue
    match = re.fullmatch(
        r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",
        " ".join(entry.split()),
    )
    if not match:
        raise SystemExit(f"Unexpected audit entry: {entry!r}")
    seen.append(match[1])
    axioms = set(match[2].split(", ")) if match[2] else set()
    if axioms - allowed:
        raise SystemExit(f"Unexpected axioms for {match[1]}: {axioms - allowed}")
if not expected or sorted(seen) != sorted(expected):
    raise SystemExit("Audit output does not match the declarations in Audit.lean")
print(f"Checked {len(seen)} declarations.")
