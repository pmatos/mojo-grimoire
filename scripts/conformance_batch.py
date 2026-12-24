"""Finds the programs whose result a compiler repeats, many to a build
(docs/decisions/conformance-pin.md#programs-built-together).

Most of the time of a build goes to what every program needs, so a build of
200 programs takes about as long as four builds of one. `repeated` takes programs
that finished on another compiler. It checks that the compiler accepts them,
as the modules of a package. Then it puts them into one binary, each as a
module of its own with its text unchanged, and runs each `main` in a process
of its own.

A batch says only "this program still gives its recorded result", never what
another result is. The caller builds by itself every program that the batch
does not vouch for: one whose lines differ, one that the compiler rejects,
one whose batch crashed the compiler, and one that does not fit in a batch.
"""

from __future__ import annotations

import re
import subprocess
import tempfile
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from itertools import repeat
from pathlib import Path

import conformance_cases
import conformance_input
from conformance_compiler import (
    ERROR_LINE,
    FP_MODE,
    TIMEOUT,
    Result,
    lines,
    program_flags,
)

SIZE = 200
# So few programs of a batch that crashed the compiler are built by themselves
# at once: more halves would cost as many builds.
FEW = 4
BUILD_TIMEOUT = 300
# One in so many of the programs that the batches vouch for is built by itself
# all the same, to count what a batch misses.
SAMPLE = 20

MAIN = re.compile(r"^def main\(\)", re.MULTILINE)
Batch = list[tuple[Path, Result]]
NAMED = re.compile(r"\bbatched_(\d+)\.mojo:\d+:\d+: (error|note): ")


def fits(program: Path, expected: Result | None) -> bool:
    """Whether a program can share a binary: it finished, it is one file with
    one `main`, and it needs no input and no flags of its own."""
    return (
        expected is not None
        and expected.outcome == "finished"
        and conformance_cases.folder(program) is None
        and not conformance_input.input_file(program).exists()
        and not program_flags(program)
        and len(MAIN.findall(program.read_text())) == 1
    )


def dispatcher(count: int) -> str:
    """A program that runs the `main` of the module that its argument names."""
    modules = "".join(f"import batched_{n}\n" for n in range(count))
    calls = "".join(
        f"    if chosen == {n}:\n        batched_{n}.main()\n" for n in range(count)
    )
    return (
        f"from std.sys import argv\n{modules}\n"
        f"def main() raises:\n    var chosen = Int(argv()[1])\n{calls}"
    )


def blamed(stderr: str) -> set[int]:
    """The modules that the errors of a failed build name, or else its notes,
    since an error found late may name only a file of the library."""
    found: dict[str, set[int]] = {"error": set(), "note": set()}
    for line in stderr.splitlines():
        if m := NAMED.search(line):
            found[m.group(2)].add(int(m.group(1)))
    return found["error"] or found["note"]


def same_run(binary: Path, number: int, expected: Result) -> bool:
    """Whether the program's run in the batch gives its recorded result."""
    given = conformance_input.Input(args=(str(number),))
    try:
        run, wrote = conformance_input.run_program(binary, given, TIMEOUT)
    except (subprocess.TimeoutExpired, OSError):
        return False
    return (run.returncode, lines(run.stdout), wrote) == (
        0,
        expected.stdout,
        expected.wrote,
    )


class NotBuilt(Exception):
    """A command that failed on a batch, with what it wrote to stderr."""

    def __init__(self, stderr: str):
        super().__init__(stderr)
        found = ERROR_LINE.search(stderr)
        self.blamed = blamed(stderr) if found else set()


def compile_batch(command: list[str]) -> None:
    done = subprocess.run(
        command,
        capture_output=True,
        text=True,
        errors="backslashreplace",
        timeout=BUILD_TIMEOUT,
        check=False,
    )
    if done.returncode != 0:
        raise NotBuilt(done.stderr)


def accepted(batch: Batch, mojo: str) -> set[Path]:
    """The batch, when the compiler accepts every program of it as a module
    of a package. A build does not show that: of an imported module, it checks
    only what `main` needs. A package may hold no `main`, so each has another
    name here."""
    with tempfile.TemporaryDirectory(prefix="conformance-batch-") as tmp:
        package = Path(tmp) / "batch"
        package.mkdir()
        (package / "__init__.mojo").touch()
        for n, (program, _) in enumerate(batch):
            text = MAIN.sub("def batched_main()", program.read_text())
            (package / f"batched_{n}.mojo").write_text(text)
        compile_batch([mojo, "precompile", str(package), "-o", f"{package}.mojoc"])
    return {program for program, _ in batch}


def same_lines(batch: Batch, mojo: str, flags: tuple[str, ...]) -> set[Path]:
    """The programs of a batch that give their recorded results when they are
    built into one binary."""
    with tempfile.TemporaryDirectory(prefix="conformance-batch-") as tmp:
        root = Path(tmp)
        for n, (program, _) in enumerate(batch):
            (root / f"batched_{n}.mojo").write_text(program.read_text())
        source, binary = root / "batch.mojo", root / "batch"
        source.write_text(dispatcher(len(batch)))
        compile_batch([mojo, "build", *FP_MODE, *flags, str(source), "-o", str(binary)])
        return {p for n, (p, old) in enumerate(batch) if same_run(binary, n, old)}


def divided(batch: Batch, attempt: Callable[[Batch], set[Path]]) -> set[Path]:
    """What `attempt` gives for a batch. When it fails, the programs that the
    compiler blames leave the batch; when it blames none, as when it crashes,
    the batch is halved."""
    if not batch:
        return set()
    try:
        return attempt(batch)
    except (subprocess.TimeoutExpired, OSError):
        return set()
    except NotBuilt as failure:
        out = failure.blamed
    if out:
        kept = [item for n, item in enumerate(batch) if n not in out]
        return divided(kept, attempt)
    if len(batch) <= FEW:
        return set()
    half = len(batch) // 2
    return divided(batch[:half], attempt) | divided(batch[half:], attempt)


def repeated(
    expected: dict[Path, Result | None],
    mojo: str,
    levels: Iterable[tuple[str, ...]],
    jobs: int,
    size: int = SIZE,
) -> set[Path]:
    """The programs of `expected` that the compiler accepts, and that give
    their recorded result in a batch with each of the flags in `levels`."""
    left = [(p, old) for p, old in expected.items() if old and fits(p, old)]
    attempts: list[Callable[[Batch], set[Path]]] = [partial(accepted, mojo=mojo)]
    attempts += [partial(same_lines, mojo=mojo, flags=flags) for flags in levels]
    with ThreadPoolExecutor(jobs) as pool:
        for attempt in attempts:
            batches = [left[i : i + size] for i in range(0, len(left), size)]
            found = pool.map(divided, batches, repeat(attempt))
            same = set().union(*found)
            left = [item for item in left if item[0] in same]
    return {p for p, _ in left}


def sample(programs: Iterable[Path], turn: int, one_in: int = SAMPLE) -> set[Path]:
    """One in `one_in` of the programs, others at each turn, so that as many
    turns take them all."""
    return set(sorted(programs)[turn % one_in :: one_in])
