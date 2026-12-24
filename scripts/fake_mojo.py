#!/usr/bin/env python3
"""A stand-in compiler for scripts/test_conformance.py, called as
`fake_mojo.py build [FLAG...] PROGRAM -o BINARY` or
`fake_mojo.py precompile PACKAGE -o FILE`, which only checks each module.

It rejects a program that contains REJECT, and builds any other into a
script that prints its PRINT lines and fails when it contains FAIL; it
prints the text of a `print("text")` too. A line `LEVEL L text` prints text
only when built with the flag L, and `CRASH L` makes the build with L crash
with no error; `CRASH build` crashes every build. A failed run built with -O0
also writes the runtime's assertion line.

A program that imports the modules of a batch (scripts/conformance_batch.py)
is built into a script that does what the module of its argument's number
does. That build does not see UNUSED, which rejects a program elsewhere. A
line `BATCHED text` prints text only there, and `ALONE text` only when
the program is built by itself.
"""

import re
import sys
from pathlib import Path


def script(path: Path, args: list[str], batched: bool) -> str:
    """The shell commands that do what the program at `path` does."""
    src = path.read_text()
    lines = src.splitlines()
    out = [line.split("PRINT ", 1)[1] for line in lines if "PRINT " in line]
    out += [line.split('"')[1] for line in lines if 'print("' in line]
    for line in lines:
        if line.startswith("# LEVEL ") and line.split()[2] in args:
            out.append(line.split(None, 3)[3])
        if line.startswith("# BATCHED " if batched else "# ALONE "):
            out.append(line.split(None, 2)[2])
    code = 1 if "FAIL" in src else 0
    if code and "-O0" in args:
        out.append(f"At: {path}:1:1: Assert Error: boom")
    return "".join(f"echo '{x}'\n" for x in out) + f"exit {code}\n"


args = sys.argv[1:]
binary = Path(args[args.index("-o") + 1])
modules = []
if args[0] == "precompile":
    files = sorted(Path(args[1]).glob("*.mojo"))
else:
    program = Path(next(a for a in args if a.endswith(".mojo")))
    modules = re.findall(r"^import (batched_\d+)$", program.read_text(), re.MULTILINE)
    files = [program.with_name(f"{m}.mojo") for m in modules] or [program]
for file in files:
    for line in file.read_text().splitlines():
        if line.startswith("# CRASH ") and line.split()[2] in args:
            print("Segmentation fault", file=sys.stderr)
            sys.exit(139)
wrong = "REJECT" if modules else "REJECT|UNUSED"
rejected = [file for file in files if re.search(wrong, file.read_text())]
for file in rejected:
    print(f"{file}:1:1: error: use of uninitialized value 'a'", file=sys.stderr)
if rejected:
    sys.exit(1)
if args[0] == "precompile":
    sys.exit(0)
if modules:
    cases = [f"{n})\n{script(f, args, True)};;\n" for n, f in enumerate(files)]
    text = "case $1 in\n" + "".join(cases) + "esac\n"
else:
    text = script(program, args, False)
binary.write_text("#!/bin/sh\n" + text)
binary.chmod(0o755)
