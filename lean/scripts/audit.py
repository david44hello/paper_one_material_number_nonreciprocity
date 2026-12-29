#!/usr/bin/env python3
"""Mechanical verification audit for the NonreciprocalMaxwell Lean 4 package."""
# Copyright (C) Dave Goel 2026--now. See LICENSE.

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = ("sorry", "admit", "native_decide", "unsafe", "implemented_by", "extern")


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    comp_path = root / "comparator.json"
    comp = json.loads(comp_path.read_text(encoding="utf-8"))
    chal_rel = Path(*comp["challenge_module"].split(".")).with_suffix(".lean")

    errors: list[str] = []

    # 1. Check all non-challenge .lean files for forbidden tokens and custom axioms.
    for p in sorted(root.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        rel = p.relative_to(root)
        txt = p.read_text(encoding="utf-8")
        if rel != chal_rel:
            for tok in FORBIDDEN_TOKENS:
                if re.search(rf"\b{tok}\b", txt):
                    errors.append(f"{rel}: contains forbidden token '{tok}'")
            if re.search(r"^\s*(?:private\s+|public\s+|protected\s+)?axiom\b", txt, re.M):
                errors.append(f"{rel}: declares custom axiom")

    # 2. Check PrintAxioms.lean output via `lake env lean PrintAxioms.lean`.
    proc = subprocess.run(
        ["lake", "env", "lean", "PrintAxioms.lean"],
        cwd=root,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        errors.append(f"PrintAxioms.lean failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
    else:
        seen = 0
        for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", proc.stdout, re.S):
            seen += 1
            name = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            if bad:
                errors.append(f"{name}: disallowed axioms {sorted(bad)}")
        for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", proc.stdout):
            seen += 1
        if seen < len(comp.get("theorem_names", [])):
            errors.append(f"PrintAxioms printed {seen} theorems, expected at least {len(comp.get('theorem_names', []))}")

    if errors:
        print("AUDIT FAIL:")
        for e in errors:
            print(f"  - {e}")
        return 1
    print(f"AUDIT PASS: 0 sorry, 0 custom axioms, all printed theorems depend only on {sorted(ALLOWED_AXIOMS)}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
