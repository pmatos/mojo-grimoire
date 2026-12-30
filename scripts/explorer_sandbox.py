"""The sandbox in which the explorer runs every compiler, program and model
(docs/decisions/conformance-explorer.md#the-sandbox).

It is bubblewrap's `bwrap`. Inside it, a process sees the system's own
programs and libraries, the files it was given to read, and the run's
directory, the only one it can write to besides small ones in memory. It has no network, sees no process of the outside, and inherits none of the
server's environment. Nothing falls back to running without it: when it
cannot start, neither does the run.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path

TMP_SIZE = 256 << 20
PATH = "/usr/local/bin:/usr/bin:/bin"
# The parts of the system that a compiler, its linker and a program need.
# /etc holds only what finds libraries and, on Debian, `cc`.
SYSTEM = ("/bin", "/sbin", "/lib", "/lib32", "/lib64")
OPTIONAL = (
    "/etc/alternatives",
    "/etc/ld.so.cache",
    "/etc/ld.so.conf",
    "/etc/ld.so.conf.d",
    "/sys/devices/system/cpu",
)
MISSING = (
    "bubblewrap is not installed. The explorer runs programs only in its "
    "sandbox. Install it with `pacman -S bubblewrap`, `apt install bubblewrap` "
    "or `dnf install bubblewrap`. It exists only for Linux."
)


def _system() -> list[str]:
    args = ["--ro-bind", "/usr", "/usr"]
    for name in SYSTEM:
        path = Path(name)
        if path.is_symlink():
            args += ["--symlink", os.readlink(path), name]
        elif path.is_dir():
            args += ["--ro-bind", name, name]
    for name in OPTIONAL:
        args += ["--ro-bind-try", name, name]
    return args


def _scratch(path: str) -> list[str]:
    """An empty directory in memory, which only this run sees."""
    return ["--size", str(TMP_SIZE), "--tmpfs", path]


def command(reads: list[Path], cwd: Path, status: int, env: dict[str, str]) -> list:
    """The `bwrap` command, to put before a program's own, that runs it in
    `cwd` with only `reads` to read. `bwrap` reports on the descriptor
    `status`. OSError when it is not installed."""
    bwrap = shutil.which("bwrap")
    if bwrap is None:
        raise OSError(MISSING)
    args = [bwrap, "--unshare-all", "--die-with-parent", "--clearenv"]
    given = {"PATH": PATH, "HOME": str(cwd), "TMPDIR": str(cwd), "LANG": "C.UTF-8"}
    for name, value in {**given, **env}.items():
        args += ["--setenv", name, value]
    args += [*_system(), "--proc", "/proc", "--dev", "/dev"]
    args += [*_scratch("/dev/shm"), "--remount-ro", "/dev", *_scratch("/tmp")]
    for path in reads:
        args += ["--ro-bind", str(path), str(path)]
        # An older wrapper keeps the compiler's cache here, whatever it is told.
        if (cache := path / "home" / "cache").is_dir():
            args += _scratch(str(cache))
    args += ["--bind", str(cwd), str(cwd), "--chdir", str(cwd)]
    args += ["--remount-ro", "/", "--json-status-fd", str(status), "--"]
    return args


def ran(status: bytes) -> bool:
    """Whether what `bwrap` reported says that the command started: it gives
    an exit code for a command it ran, and none when it or the sandbox could
    not start. Its own exit code, 1, says nothing: a program may have it too."""
    for line in status.splitlines():
        try:
            if "exit-code" in json.loads(line):
                return True
        except ValueError:
            continue
    return False


def compiler_reads(mojo: str) -> list[Path]:
    """What a build must read: the installation that scripts/install-mojo.sh
    made around the wrapper, and the Python that its environment links to.
    For any other compiler, its own file."""
    wrapper = Path(shutil.which(mojo) or mojo).absolute()
    root = wrapper.parent
    python = root / "venv" / "bin" / "python"
    if not (python.exists() and (root / "home").is_dir()):
        return [wrapper]
    reads = [root]
    # Each installation on the way of its links: uv links a minor version to
    # its patch release.
    while python.is_symlink():
        python = python.parent / python.readlink()
        for base in (python.parent.parent, python.resolve().parent.parent):
            inside = base.is_relative_to("/usr") or base.is_relative_to(root)
            if not inside and base not in reads:
                reads.append(base)
    return reads


def problem() -> str | None:
    """Why no program can run in the sandbox here; None when one can."""
    try:
        with open(os.devnull, "wb") as status:
            argv = command([], Path("/tmp"), status.fileno(), {})
            proc = subprocess.run(
                [*argv, "true"],
                pass_fds=(status.fileno(),),
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
    except (OSError, subprocess.TimeoutExpired) as e:
        return str(e)
    if proc.returncode != 0:
        return (
            f"bubblewrap cannot make a sandbox here: {proc.stderr.strip()}. "
            "It needs unprivileged user namespaces."
        )
    return None
