"""The differential run of scripts/conformance.py (#292): generated programs
run by the model and by the compiler, compared, and every disagreement
shrunk (docs/decisions/conformance-generated.md).

    scripts/conformance.py differ --mojo WRAPPER --seed S --count N
        [--fragment full|scalar] [--rejected] [--variants] [--jobs J] [--out DIR]

The model's executable writes the programs of the seeds S to S + N - 1,
each with the outcome it predicts, or with --rejected the mutations of
them that it rejects, and with --variants beside each program the variants
that it shows equivalent to it, which the compiler must agree on too
(#504). Each is built with the compiler at the default -O3
and run, J at a time (4 unless --jobs says), and compared with the model's
outcome as `check` compares a suite program. A disagreement is shrunk: the
model writes the programs one step smaller, and the first that the
compiler still disagrees with in the same way, by its outcome, its output
or its class, takes its place, until none does. The shrunk program is
then built at -O0: a disagreement that is gone there is a compiler bug
(#242).

A shrunk program whose text is that of a suite program named by a ruled
compiler bug, in known.json or compiler-bugs.json, is listed with its
entry, not reported again. Every other disagreement is written to DIR
(differ-out unless --out says): NAME.mojo, the program, NAME.min.mojo, the
shrunk one, and NAME.txt, how they disagree. A build that fails with no
error from the compiler, or times out, is reported too. The command exits
with 1 when it reports anything, and with 2 when it could not run.
"""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from conformance_compiler import LEVELS, Result, build_at, wrapper_problem

# The most programs the compiler builds to shrink one disagreement.
SHRINK_BUILDS = 400


def options(args: list[str]) -> dict:
    """The options of `differ`; ValueError when one is missing or unknown."""
    opts = {"fragment": "full", "jobs": 4, "out": "differ-out"}
    opts |= {"rejected": False, "variants": False}
    rest = list(args)
    while rest:
        arg = rest.pop(0)
        if arg in ("--rejected", "--variants"):
            opts[arg[2:]] = True
        elif arg in ("--mojo", "--seed", "--count", "--fragment", "--jobs", "--out"):
            if not rest:
                raise ValueError(f"no value for {arg}")
            opts[arg[2:]] = rest.pop(0)
        else:
            raise ValueError(f"not an option: {arg}")
    for name in ("mojo", "seed", "count"):
        if name not in opts:
            raise ValueError(f"no --{name}")
    for name in ("seed", "count", "jobs"):
        if not str(opts[name]).isdigit():
            raise ValueError(f"--{name} takes a number")
        opts[name] = int(opts[name])
    return opts


def model_outcome(program: Path) -> Result:
    """The outcome the model predicts, written beside the program."""
    return Result.from_json(json.loads(program.with_suffix(".json").read_text()))


def kind(problems: list[str]) -> str:
    """How a comparison disagrees: by the outcome, the output or the class."""
    return problems[0].split(":", 1)[0] if problems else ""


def normalized(text: str) -> str:
    """A program's text without comments or blank lines."""
    kept = (line.split("#", 1)[0].rstrip() for line in text.splitlines())
    return "\n".join(line for line in kept if line)


def ruled_sources(ruled: dict[str, str], suite: Path) -> dict[str, str]:
    """The normalized text of each suite program a ruled bug names, with its
    entry."""
    from conformance import name_of, programs

    paths = {name_of(p, suite): p for p in programs(suite)}
    found = {}
    for name, entry in ruled.items():
        if path := paths.get(name):
            found[normalized(path.read_text())] = entry
    return found


def shrink(program: Path, problems, mojo, patterns, model, compare, work: Path):
    """The smallest program that the model shrinks `program` to and that the
    compiler still disagrees with in the same way, and how."""
    builds, step = 0, 0
    while builds < SHRINK_BUILDS:
        out = work / f"step{step}"
        smaller = subprocess.run(
            [str(model), "shrink", str(program), "--out", str(out)],
            capture_output=True,
            check=False,
        )
        if smaller.returncode != 0:
            return program, problems
        for candidate in sorted(out.glob("*.mojo")):
            builds += 1
            found = compare(
                build_at(candidate, mojo, patterns, ()), model_outcome(candidate)
            )
            if found and kind(found) == kind(problems):
                program, problems = candidate, found
                break
            if builds >= SHRINK_BUILDS:
                break
        else:
            return program, problems
        step += 1
    return program, problems


def at_o0(program: Path, mojo, patterns, compare) -> list[str]:
    """How the model disagrees with the compiler's -O0 build."""
    return compare(
        build_at(program, mojo, patterns, LEVELS["-O0"]), model_outcome(program)
    )


def report(name, program, shrunk, problems, o0, out: Path) -> str:
    """Writes a disagreement to `out` and gives its summary; `o0` is how the
    shrunk program disagrees with the compiler's -O0 build."""
    out.mkdir(parents=True, exist_ok=True)
    (out / f"{name}.mojo").write_text(program.read_text())
    (out / f"{name}.min.mojo").write_text(shrunk.read_text())
    level = "the same at -O0" if o0 else "gone at -O0, a compiler bug"
    lines = [*problems, f"-O0: {level}", *(f"  {p}" for p in o0 if o0 != problems)]
    (out / f"{name}.txt").write_text("\n".join(lines) + "\n")
    return f"{name}: {problems[0]} ({level})"


def differ(args, model, ruled, patterns, compare, suite: Path) -> int:
    try:
        opts = options(args)
    except ValueError as e:
        print(f"{e}\n{__doc__}", file=sys.stderr)
        return 2
    mojo = opts["mojo"]
    if why := wrapper_problem(mojo):
        print(why, file=sys.stderr)
        return 2
    known = ruled_sources(ruled, suite)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        gen = [str(model), "generate", "--fragment", opts["fragment"]]
        gen += [f"--{o}" for o in ("rejected", "variants") if opts[o]]
        gen += ["--seed", str(opts["seed"]), "--count", str(opts["count"])]
        made = subprocess.run([*gen, "--out", str(work / "gen")], check=False)
        if made.returncode not in (0, 1):
            print("the model could not generate the programs", file=sys.stderr)
            return 2
        progs = sorted((work / "gen").glob("*.mojo"))
        with ThreadPoolExecutor(opts["jobs"]) as pool:
            results = list(pool.map(lambda p: build_at(p, mojo, patterns, ()), progs))
        counts = {"agree": 0, "known": 0, "disagree": 0, "could not be built": 0}
        reported = []
        for program, result in zip(progs, results, strict=True):
            name = program.stem
            if result.outcome == "error":
                counts["could not be built"] += 1
                reported.append(f"{name}: the compiler failed: {result.detail}")
                continue
            problems = compare(result, model_outcome(program))
            if not problems:
                counts["agree"] += 1
                continue
            shrunk, found = shrink(
                program, problems, mojo, patterns, model, compare, work / name
            )
            if entry := known.get(normalized(shrunk.read_text())):
                counts["known"] += 1
                print(f"{name}: a known disagreement, {entry}")
                continue
            counts["disagree"] += 1
            o0 = at_o0(shrunk, mojo, patterns, compare)
            out = Path(opts["out"])
            reported.append(report(name, program, shrunk, found, o0, out))
    summary = ", ".join(f"{v} {k}" for k, v in counts.items())
    print(f"{len(progs)} generated programs: {summary}")
    for line in reported:
        print(line, file=sys.stderr)
    return 1 if reported else 0
