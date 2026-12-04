#!/usr/bin/env python3
"""A stand-in for the model's executable in scripts/test_conformance_differ.py,
called as `fake_model.py generate [OPTION...] --seed S --count N --out DIR`
or `fake_model.py shrink FILE --out DIR`.

Its outcome for a program is fake_mojo.py's, but that it never prints the
text of a `print("text")`: a program that holds one disagrees with the
stand-in compiler. `generate` writes the program PROGRAMS[seed % 3] of each
seed as DIR/full_SEED.mojo, and `shrink` writes the program with each of
its lines left out in turn, as DIR/0000.mojo, DIR/0001.mojo, and so on;
each with its outcome beside it.
"""

import json
import sys
from pathlib import Path

PROGRAMS = [
    "# PRINT a\n",
    '# PRINT a\nprint("x")\n# PRINT b\n',
    "# REJECT\n",
]


def write(path: Path, text: str) -> None:
    path.write_text(text)
    lines = text.splitlines()
    if "REJECT" in text:
        outcome = {"outcome": "rejected", "stdout": [], "class": "uninitializedUse"}
    else:
        printed = [line.split("PRINT ", 1)[1] for line in lines if "PRINT " in line]
        outcome = {"outcome": "finished", "stdout": printed, "class": None}
    path.with_suffix(".json").write_text(json.dumps(outcome | {"diagnostic": None}))


args = sys.argv[1:]
out = Path(args[args.index("--out") + 1])
out.mkdir(parents=True, exist_ok=True)
if args[0] == "generate":
    seed = int(args[args.index("--seed") + 1])
    for s in range(seed, seed + int(args[args.index("--count") + 1])):
        write(out / f"full_{s}.mojo", PROGRAMS[s % len(PROGRAMS)])
else:
    lines = Path(args[1]).read_text().splitlines(keepends=True)
    for i in range(len(lines)):
        write(out / f"{i:04}.mojo", "".join(lines[:i] + lines[i + 1 :]))
