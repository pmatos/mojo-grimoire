"""What a program of the suite or the probe sweep finds around it when it
runs, and what it leaves there (tests/conformance/README.md#input).

`NAME.input.json` beside `NAME.mojo`, or `input` in a case of a cases file,
holds the input, each field only if it is not empty:

- `stdin`: the bytes of standard input,
- `args`: the arguments after the program's own name,
- `env`: the variables of its environment, an object from name to text, and
- `files`: the files below the directory where it runs, an object from path
  to bytes; a path that ends in `/` is an empty directory.

Bytes are a string, written as UTF-8, or `{"latin1": "..."}`, a string with
one character for each byte.

`run_with` runs a command, the compiled program or the model on it, in an
empty directory of its own with exactly this input. So a program with no
input finds none: no file, no variable, and the end of standard input.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

SUFFIX = ".input.json"
FIELDS = ("stdin", "args", "env", "files")
# A path below the directory of the run, with no `..` in it.
PATH = re.compile(r"(?!\.\.?(?:/|$))[^/\0]+(?:/(?!\.\.?(?:/|$))[^/\0]+)*/?")

# The files that a run changed, each with its new bytes, or None for a file
# that is gone, as `to_text` writes them.
Changes = tuple[tuple[str, object], ...]


def to_bytes(data: object) -> bytes:
    """The bytes that a string or `{"latin1": ...}` stands for."""
    if isinstance(data, str):
        return data.encode()
    if isinstance(data, dict) and set(data) == {"latin1"}:
        return data["latin1"].encode("latin-1")
    raise ValueError(f"neither a text nor latin1 bytes: {data!r}")


def to_text(data: bytes) -> object:
    """The string or `{"latin1": ...}` that stands for the bytes."""
    try:
        return data.decode()
    except UnicodeDecodeError:
        return {"latin1": data.decode("latin-1")}


@dataclass(frozen=True)
class Input:
    """What a program finds around it."""

    stdin: bytes = b""
    args: tuple[str, ...] = ()
    env: dict[str, str] = field(default_factory=dict)
    files: dict[str, bytes] = field(default_factory=dict)

    @staticmethod
    def from_json(data: object) -> Input:
        """ValueError unless `data` is an input as described above."""
        if not isinstance(data, dict) or not data or set(data) - set(FIELDS):
            raise ValueError(f"an input is an object of {', '.join(FIELDS)}")
        args, env = data.get("args", []), data.get("env", {})
        files = data.get("files", {})
        if not isinstance(args, list) or not all(isinstance(a, str) for a in args):
            raise ValueError("args is no list of strings")
        if not isinstance(env, dict) or not all(
            isinstance(v, str) and k and "=" not in k for k, v in env.items()
        ):
            raise ValueError("env is no object of strings")
        if not isinstance(files, dict) or not all(map(PATH.fullmatch, files)):
            raise ValueError("files has a path that leaves the directory")
        return Input(
            to_bytes(data.get("stdin", "")),
            tuple(args),
            env,
            {path: to_bytes(content) for path, content in files.items()},
        )


def input_file(program: Path) -> Path:
    return program.with_suffix(SUFFIX)


def input_of(program: Path) -> Input:
    """The input that is written beside a program, or none."""
    try:
        text = input_file(program).read_text()
    except FileNotFoundError:
        return Input()
    return Input.from_json(json.loads(text))


def contents(root: str, below: str = "") -> dict[str, bytes]:
    """The files below `root`, by path. A run of the sweep looks at thousands
    of empty directories, so this lists each once."""
    found = {}
    with os.scandir(root) as entries:
        for entry in entries:
            if entry.is_dir(follow_symlinks=False):
                found |= contents(entry.path, f"{below}{entry.name}/")
            elif entry.is_file(follow_symlinks=False):
                found[below + entry.name] = Path(entry.path).read_bytes()
    return found


def changes(before: dict[str, bytes], after: dict[str, bytes]) -> Changes:
    """The files that differ, in order."""
    paths = sorted(before.keys() | after.keys())
    return tuple(
        (p, to_text(after[p]) if p in after else None)
        for p in paths
        if before.get(p) != after.get(p)
    )


def run_with(
    command: list[str], given: Input, timeout: float, env: dict[str, str] | None = None
) -> tuple[subprocess.CompletedProcess[str], Changes]:
    """Runs a command in a directory that holds the files of `given`, with its
    standard input and, unless `env` says otherwise, just its variables. Gives
    the process and what it changed in the directory."""
    with tempfile.TemporaryDirectory(prefix="conformance-run-") as tmp:
        root = Path(tmp)
        for path, content in given.files.items():
            target = root / path
            if path.endswith("/"):
                target.mkdir(parents=True, exist_ok=True)
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(content)
        before = contents(tmp)
        run = subprocess.run(
            command,
            cwd=root,
            env=given.env if env is None else env,
            input=given.stdin,
            capture_output=True,
            timeout=timeout,
            check=False,
        )
        after = contents(tmp)
    # A miscompiled program can print bytes that are not UTF-8.
    out, err = (b.decode(errors="backslashreplace") for b in (run.stdout, run.stderr))
    text = subprocess.CompletedProcess(run.args, run.returncode, out, err)
    return text, changes(before, after)


def run_program(binary: Path, given: Input, timeout: float):
    """Runs a compiled program."""
    return run_with([str(binary), *given.args], given, timeout)


def run_on_model(model: Path, program: Path, given: Input, timeout: float):
    """Runs the model on a program, whose surroundings it reads from the
    directory and the standard input that it is given."""
    env = [arg for k, v in given.env.items() for arg in ("--env", f"{k}={v}")]
    options = ["--root", ".", "--stdin", *env, "--", *given.args]
    command = [str(model.resolve()), str(program.resolve()), *options]
    return run_with(command, given, timeout, dict(os.environ))
