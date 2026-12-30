"""The reference compiler's side of the conformance runner,
scripts/conformance.py: how a run of a program ended, and the compiler's
result for a program, built at the default level or another one, with the
comparison of two levels (docs/decisions/conformance.md#optimization-levels).
"""

from __future__ import annotations

import re
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

import conformance_input

TIMEOUT = 120

OUTCOMES = ("finished", "rejected", "failed")


@dataclass(frozen=True)
class Result:
    """How a run of a program ended, by the compiler or by the model."""

    outcome: str
    stdout: tuple[str, ...]
    error_class: str | None = None
    detail: str | None = None
    # GM also compares the process status. The suite, sweep and explorer
    # use the same outcome, output and class as before.
    exit_code: int | None = field(default=None, compare=False)
    # `FILE:LINE` of the compiler's first error. Only a program of several
    # files records it, where the message does not say which file it is about.
    place: str | None = field(default=None, compare=False)
    # The files that the run made or changed, by path (conformance_input.py).
    wrote: conformance_input.Changes = ()

    def to_json(self, *, include_exit_code: bool = False) -> dict:
        data = {
            "outcome": self.outcome,
            "stdout": list(self.stdout),
            "class": self.error_class,
            "diagnostic": self.detail,
        }
        if include_exit_code:
            data["exit_code"] = self.exit_code
        if self.wrote:
            data["wrote"] = dict(self.wrote)
        return data

    @staticmethod
    def from_json(data: dict) -> Result:
        if not isinstance(data, dict):
            raise TypeError("the result must be a JSON object")
        output = data.get("stdout")
        if not isinstance(output, list) or not all(isinstance(s, str) for s in output):
            raise TypeError("stdout must be a list of strings")
        if data.get("outcome") not in OUTCOMES:
            raise ValueError(f"unknown outcome {data.get('outcome')!r}")
        return Result(
            data["outcome"],
            tuple(output),
            data.get("class"),
            exit_code=data.get("exit_code"),
            wrote=tuple(sorted(data.get("wrote", {}).items())),
        )


def lines(text: str) -> tuple[str, ...]:
    """The lines of a program's standard output."""
    return tuple(text.splitlines())


# --- the compiler ---------------------------------------------------------

ERROR_LINE = re.compile(r"error: (.*)")
CONSTRAINT_NOTE = re.compile(r"note: (constraint failed: .*)")
REBIND_NOTE = re.compile(
    r"note: error: (rebind input type '.*' does not match result type '.*')$"
)
EVALUATE_NOTE = "note: failed to compile-time evaluate function call"


def first_error(stderr: str) -> str:
    """The message of the compiler's first error, without its location, with
    the constraint or rebind note of a failed instantiation, or else the note
    that code failed when it ran at compile time (#1814)."""
    lines = stderr.splitlines()
    for i, line in enumerate(lines):
        if m := ERROR_LINE.search(line):
            message = m.group(1).strip()
            if message == "function instantiation failed":
                evaluated = False
                for later in lines[i + 1 :]:
                    # A rebind note itself contains "error:" (#1413).
                    if n := REBIND_NOTE.search(later):
                        return f"{message}: {n.group(1)}"
                    if ERROR_LINE.search(later):
                        break
                    if n := CONSTRAINT_NOTE.search(later):
                        return f"{message}: {n.group(1).strip()}"
                    evaluated = evaluated or later.endswith(EVALUATE_NOTE)
                if evaluated:
                    return f"{message}: {EVALUATE_NOTE.removeprefix('note: ')}"
            return message
    return stderr.strip().splitlines()[0] if stderr.strip() else ""


ERROR_PLACE = re.compile(r"^(.+?:\d+):\d+: error: ")


def first_place(stderr: str) -> str | None:
    """The file and line of the compiler's first error, if it gives them."""
    line = next((e for e in stderr.splitlines() if ERROR_LINE.search(e)), "")
    m = ERROR_PLACE.match(line)
    return m.group(1) if m else None


ASSERT_LINE = re.compile(r"^At: \S+: Assert Error: (.*)$")
EMPTY_OPTIONAL = (
    "`Optional.value()` called on empty `Optional`. Consider using `if optional:` "
    "to check whether the `Optional` is empty before calling `.value()`, "
    "or use `.or_else()` to provide a default value."
)
# What `v[T]` says of a variant that holds another type (#2059).
OTHER_TYPE = "get: wrong variant type"
PROGRAM_LINE = re.compile(
    r"ABORT: (/[^\0]+):[1-9][0-9]*:[1-9][0-9]*: "
    f"({re.escape(EMPTY_OPTIONAL)}|{re.escape(OTHER_TYPE)})"
)

EMPTY_TAKE = EMPTY_OPTIONAL.replace(".value()", ".take()")
NEGATIVE_POWER = (
    "an integer cannot be raised to a negative power; "
    "use a floating point base, e.g. 'Float64(x) ** n'"
)
# The failures of text functions, two of which name the number (#1820).
TEXT_FAILURES = (
    r"codepoint index is out of bounds: -?[0-9]+",
    r"chr\(-?[0-9]+\) is not a valid Unicode codepoint",
    r"Layout: `length` must be >= 0",
)
# The failures of the methods of a variant that take out its value (#2059).
VARIANT_FAILURES = (
    "taking the wrong type!",
    "taking out the wrong type!",
    r"Variant\.deinit_with: wrong variant type",
)
# The failure of a call of a C function that its library lacks, which names
# the function with any text, also none (#2506).
MISSING_SYMBOL = r"symbol not found: [^\0]*"
LIBRARY_LINE = re.compile(
    r"ABORT: Mojo/stdlib/std/(?:\w+/)*\w+\.mojo:[1-9][0-9]*:[1-9][0-9]*: "
    f"({'|'.join((re.escape(EMPTY_TAKE), re.escape(NEGATIVE_POWER), *TEXT_FAILURES, *VARIANT_FAILURES, MISSING_SYMBOL))})"
)


def failed_output(stdout: str, program: Path) -> tuple[tuple[str, ...], str | None]:
    """Separate the runtime's failure reason from the lines the program printed."""
    output = lines(stdout)
    # A cached build can name the same file in an earlier checkout (#1332).
    if (
        output
        and (abort := PROGRAM_LINE.fullmatch(output[-1]))
        and abort.group(1).endswith("/" + program.name)
    ):
        return output[:-1], abort.group(2)
    # The library names its own source, not the program's (#1331, #1332, #1820).
    if output and (abort := LIBRARY_LINE.fullmatch(output[-1])):
        return output[:-1], abort.group(1)

    printed, assertion = [], None
    for line in output:
        if m := ASSERT_LINE.match(line):
            assertion = assertion or m.group(1)
        else:
            printed.append(line)
    return tuple(printed), assertion


def classify(message: str, patterns: list[tuple[str, str]]) -> str | None:
    """The class of the first pattern that the diagnostic matches."""
    for pattern, cls in patterns:
        if re.search(pattern, message):
            return cls
    return None


# Every build that is compared keeps the optimizer from merging a product
# and a sum, which changes the last digit where there is no bug
# (docs/decisions/semantics-numbers.md#one-rounding-or-two).
FP_MODE = ("--fp-mode", "contract=off")

# A program that calls GMP links its shared library, by the name that a
# system has without the development files (#1907).
GMP = ("-Xlinker", "-l:libgmp.so.10")


def link_flags(program: Path) -> tuple[str, ...]:
    """The flags that link the C libraries whose functions the program calls."""
    calls_gmp = program.is_file() and '"__gmpz_' in program.read_text()
    return GMP if calls_gmp else ()


# The model's build is for a plain x86-64 processor, whatever machine runs
# the suite, so a program that asks about the processor is built for that
# one (docs/decisions/semantics-build.md, #1947).
ASKS_PROCESSOR = re.compile(
    r"\b(CompilationTarget|simd_width_of|simd_byte_width|simd_bit_width)\b"
)
PLAIN_PROCESSOR = ("--target-cpu", "x86-64")


def target_flags(source: str) -> tuple[str, ...]:
    """The flags that choose the processor for a program of the text `source`."""
    return PLAIN_PROCESSOR if ASKS_PROCESSOR.search(source) else ()


def program_flags(program: Path) -> tuple[str, ...]:
    """The flags that the text of the program asks for."""
    source = program.read_text() if program.is_file() else ""
    return (*link_flags(program), *target_flags(source))


def run_compiler(
    program: Path,
    mojo: str,
    patterns: list[tuple[str, str]],
    flags: tuple[str, ...] = (),
) -> Result:
    """The compiler's result for a program, built with the default -O3, or
    with `flags`, such as another optimization level, and always with
    FP_MODE. A build that fails with no error from the compiler, such as a
    crash or a wrapper that cannot run, is an "error", never a rejection."""
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "program"
        build = subprocess.run(
            [
                mojo,
                "build",
                *FP_MODE,
                *flags,
                *program_flags(program),
                str(program),
                "-o",
                str(binary),
            ],
            capture_output=True,
            text=True,
            errors="backslashreplace",
            timeout=TIMEOUT * 5,
            check=False,
        )
        if build.returncode != 0:
            if not ERROR_LINE.search(build.stderr):
                tail = build.stderr.strip()[-200:]
                return Result(
                    "error", (), None, f"build exit {build.returncode}: {tail}"
                )
            message = first_error(build.stderr)
            return Result(
                "rejected",
                (),
                classify(message, patterns),
                message,
                build.returncode,
                first_place(build.stderr),
            )
        given = conformance_input.input_of(program)
        run, wrote = conformance_input.run_program(binary, given, TIMEOUT)
        if run.returncode == 0:
            return Result("finished", lines(run.stdout), exit_code=0, wrote=wrote)
        printed, reason = failed_output(run.stdout, program)
        detail = reason or first_error(run.stderr) or f"exit {run.returncode}"
        return Result("failed", printed, None, detail, run.returncode, wrote=wrote)


# --- optimization levels --------------------------------------------------

# The builds that the level sweep compares; -O3 is the default level.
LEVELS = {
    "-O0": ("-O0",),
    "-O1": ("-O1",),
    "-O2": ("-O2",),
    "-O3": ("-O3",),
    "ASSERT=all": ("-D", "ASSERT=all"),
}
INSTANTIATION = "function instantiation failed"


def same_first_error(a: str | None, b: str | None) -> bool:
    """Whether two builds gave the same first error. A failed instantiation
    whose constraint note one build left out agrees with the noted one."""
    if a == b:
        return True
    short, full = sorted((a or "", b or ""), key=len)
    return short == INSTANTIATION and full.startswith(INSTANTIATION + ": ")


def level_differences(reference: Result, other: Result, level: str) -> list[str]:
    """How the compiler's result at another level differs from its result
    at the default -O3; empty when they agree. Both come from run_compiler,
    which separates printed lines from runtime diagnostics. A failed
    run's detail can be a stack frame that changes from run to run, so
    only the outcome and printed lines are compared for failures."""
    if reference.outcome != other.outcome:
        return [f"outcome: {reference.outcome} at -O3, {other.outcome} at {level}"]
    problems = []
    if reference.stdout != other.stdout:
        problems.append(
            f"output: {list(reference.stdout)} at -O3, {list(other.stdout)} at {level}"
        )
    if reference.wrote != other.wrote:
        problems.append(
            f"files: {dict(reference.wrote)} at -O3, {dict(other.wrote)} at {level}"
        )
    if reference.outcome == "rejected" and not same_first_error(
        reference.detail, other.detail
    ):
        problems.append(
            f"first error: {reference.detail!r} at -O3, {other.detail!r} at {level}"
        )
    return problems


def build_at(program: Path, mojo: str, patterns, flags: tuple[str, ...]) -> Result:
    """The compiler's result with `flags`; a build or run that times out,
    or a wrapper that cannot start, is an "error" too."""
    try:
        return run_compiler(program, mojo, patterns, flags)
    except subprocess.TimeoutExpired as e:
        return Result("error", (), None, f"timed out: {e.cmd[0]}")
    except OSError as e:
        return Result("error", (), None, f"cannot run: {e}")


def across_levels(program: Path, mojo: str, patterns) -> tuple[list[str], list[str]]:
    """The levels of LEVELS at which the program could not be compared,
    because its build or run ended in an "error", and how its result
    differs between the levels that could."""
    results = {lv: build_at(program, mojo, patterns, LEVELS[lv]) for lv in LEVELS}
    broken = [f"{lv}: {r.detail}" for lv, r in results.items() if r.outcome == "error"]
    reference = results["-O3"]
    differences = [
        f"{level}: {p}"
        for level, result in results.items()
        if level != "-O3" and "error" not in (reference.outcome, result.outcome)
        for p in level_differences(reference, result, level)
    ]
    return broken, differences


SMOKE = 'def main():\n    print("ok")\n'


def wrapper_problem(mojo: str) -> str | None:
    """Why the compiler cannot build and run a trivial program, if it
    cannot; a sweep or recording with a broken wrapper compares nothing."""
    with tempfile.TemporaryDirectory() as tmp:
        program = Path(tmp) / "smoke.mojo"
        program.write_text(SMOKE)
        result = build_at(program, mojo, [], ())
    if result == Result("finished", ("ok",)):
        return None
    return f"{mojo} does not build and run a trivial program: {result}"
