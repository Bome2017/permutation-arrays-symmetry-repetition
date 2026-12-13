#!/usr/bin/env python3
"""Regenerate the four audited quotient CNFs without running a SAT solver."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "encoder" / "original"))
import quotient_sb2_cnf as ENCODER  # noqa: E402


CASES = {
    "C2": {
        "c": [1, 0, 3, 2, 5, 4, 7, 6, 9, 8],
        "sha256": "38726895d43c8fbc6039bc3f95331026c1f091b1900df596f1a9906ff86a9ccc",
        "vars": 437919,
        "clauses": 2370769,
        "bytes": 48344283,
    },
    "C3a": {
        "c": [1, 2, 0, 3, 4, 5, 6, 7, 8, 9],
        "sha256": "19e68ea571cdd49dc4d509cb1b295d741e20c85fc9da0c8bb22b3103bc9a2756",
        "vars": 289089,
        "clauses": 1778199,
        "bytes": 34110857,
    },
    "C3b": {
        "c": [1, 2, 0, 4, 5, 3, 6, 7, 8, 9],
        "sha256": "973e2ad6c277ff00da9b59376e393e14ade747c5b43b92598fb163b4b8bed187",
        "vars": 189889,
        "clauses": 1016889,
        "bytes": 19395461,
    },
    "C3c": {
        "c": [1, 2, 0, 4, 5, 3, 7, 8, 6, 9],
        "sha256": "b16b5eaf3010b2c0628d302fd60c0719766a21e505eeb79b451ffcc14bb75e45",
        "vars": 150089,
        "clauses": 763359,
        "bytes": 14428144,
    },
}


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    if any(args.output.iterdir()):
        raise SystemExit("output directory must be empty")

    for name, expected in CASES.items():
        formula, _z, blocks, order = ENCODER.build_sb(10, 3, expected["c"])
        path = args.output / f"qsb2_{name}.cnf"
        path.write_text(formula.dimacs())
        actual = {
            "sha256": sha256(path),
            "vars": formula.n,
            "clauses": len(formula.cls),
            "bytes": path.stat().st_size,
        }
        for field in ("sha256", "vars", "clauses", "bytes"):
            if actual[field] != expected[field]:
                raise SystemExit(f"{name} {field}: {actual[field]} != {expected[field]}")
        print(json.dumps({"class": name, "K": blocks, "m": order, **actual}))
    print("CNF_REGENERATION=PASS")


if __name__ == "__main__":
    main()
