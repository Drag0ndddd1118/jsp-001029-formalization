#!/usr/bin/env python3
"""Fetch the exact transitive OAI.* import closure needed by JSP-001029.

Pins openai/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
fetches all required modules into ./oai_lean/ via resilient curl retries,
records the sorted list in scripts/openai_modules.txt, and audits imports.
"""
import concurrent.futures as cf
import os
import re
import subprocess
import sys
from collections import deque

COMMIT = "0a7d702ba75db81ba09de7600adeefcd637588c1"
BASE = f"https://raw.githubusercontent.com/openai/math/{COMMIT}/lean/"
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "oai_lean")
MODLIST = os.path.join(ROOT, "scripts", "openai_modules.txt")

ROOT_MODULES = [
    "OAI.NumberTheory.Vojta.Main",
    "OAI.NumberTheory.Vojta.Comparison.GeneralType",
]

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.']+)", re.M)


def fetch_module(mod: str) -> str:
    rel = mod.replace(".", "/") + ".lean"
    dst = os.path.join(OUT, rel)
    if os.path.exists(dst) and os.path.getsize(dst) > 0:
        with open(dst, "r", encoding="utf-8") as f:
            return f.read()
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    url = BASE + rel
    subprocess.run(
        ["curl", "-fsSL", "--retry", "5", "--retry-delay", "1", url, "-o", dst],
        check=True,
    )
    with open(dst, "r", encoding="utf-8") as f:
        return f.read()


def main() -> int:
    seen = set(ROOT_MODULES)
    queue = deque(ROOT_MODULES)
    non_oai = set()

    with cf.ThreadPoolExecutor(max_workers=16) as pool:
        while queue:
            batch = [queue.popleft() for _ in range(min(len(queue), 32))]
            futures = {pool.submit(fetch_module, m): m for m in batch}
            for fut in cf.as_completed(futures):
                src = fut.result()
                for imp in IMPORT_RE.findall(src):
                    if imp.startswith("OAI."):
                        if imp not in seen:
                            seen.add(imp)
                            queue.append(imp)
                    else:
                        top = imp.split(".")[0]
                        if top not in {"Mathlib", "Init", "Std", "Lean", "Batteries", "Aesop", "Qq"}:
                            non_oai.add(imp)

    os.makedirs(os.path.dirname(MODLIST), exist_ok=True)
    with open(MODLIST, "w", encoding="utf-8") as f:
        for mod in sorted(seen):
            f.write(mod + "\n")

    print(f"Fetched {len(seen)} transitive OAI modules into {OUT}")
    if non_oai:
        print(f"WARNING: unexpected external imports: {sorted(non_oai)}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
