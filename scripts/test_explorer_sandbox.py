"""Tests for the explorer's sandbox, scripts/explorer_sandbox.py.
Run: python -m unittest discover -s scripts -p 'test_explorer*.py'"""

import contextlib
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import explorer
import explorer_proc as proc
import explorer_sandbox as sandbox
import explorer_service

NONE: dict[str, int] = {}


WHY = None if os.environ.get("CI") else sandbox.problem()


def needs_sandbox(test):
    """Skips a test where bubblewrap does not work, but never in CI."""
    return unittest.skipIf(WHY is not None, str(WHY))(test)


@needs_sandbox
class Inside(unittest.TestCase):
    """What a program that runs in the sandbox can reach."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.outside = Path(self.tmp.name) / "outside"
        self.cwd = Path(self.tmp.name) / "run"
        self.outside.mkdir()
        self.cwd.mkdir()

    def sh(self, script: str, reads=()) -> proc.Proc:
        argv = ["/bin/sh", "-c", script]
        return proc.run_capped(argv, self.cwd, 20, 10000, NONE, list(reads))

    def test_reads_only_what_it_was_given(self):
        given, hidden = self.outside / "given", self.outside / "hidden"
        given.write_text("yes")
        hidden.write_text("no")
        self.assertEqual(self.sh(f"cat {given}", [given]).stdout, "yes")
        self.assertNotEqual(self.sh(f"cat {hidden}", [given]).code, 0)
        self.assertNotEqual(self.sh(f"ls {Path.home()}").code, 0)

    def test_writes_only_in_its_directory(self):
        given = self.outside / "given"
        given.write_text("yes")
        for path in (given, "/x", "/usr/x", "/etc/x", "/dev/x"):
            with self.subTest(path=path):
                p = self.sh(f"echo no > {path}", [given])
                self.assertNotEqual(p.code, 0)
        self.assertEqual(given.read_text(), "yes")
        self.assertEqual(self.sh("echo a > out; echo b > /tmp/x").code, 0)
        self.assertEqual((self.cwd / "out").read_text(), "a\n")

    def test_has_no_network(self):
        devices = self.sh("cat /proc/net/dev").stdout.splitlines()[2:]
        self.assertEqual([d.split(":")[0].strip() for d in devices], ["lo"])

    def test_sees_no_outside_process_or_environment(self):
        with mock.patch.dict(os.environ, {"A_SECRET": "x"}):
            p = self.sh("env; ls /proc")
        self.assertNotIn("A_SECRET", p.stdout)
        pids = [int(n) for n in p.stdout.split() if n.isdigit()]
        self.assertLess(len(pids), 10)

    def test_keeps_the_exit_code(self):
        for code in (0, 1, 3, 127):
            self.assertEqual(self.sh(f"exit {code}").code, code)

    def test_a_timeout_ends_every_process(self):
        script = "setsid sleep 300 & setsid sleep 300 & sleep 300"
        argv = ["/bin/sh", "-c", script]
        p = proc.run_capped(argv, self.cwd, 1, 1000, NONE, [])
        self.assertTrue(p.timed_out)

    def test_a_command_that_cannot_start_is_no_result(self):
        # bwrap exits with 1, which from the model means "rejected".
        with self.assertRaisesRegex(OSError, "did not start"):
            proc.run_capped(["/nope"], self.cwd, 5, 1000, NONE, [])
        with self.assertRaisesRegex(OSError, "did not start"):
            self.sh("true", [self.outside / "nope"])

    def test_a_program_cannot_write_the_report(self):
        forge = "for fd in 3 4 5 6 7 8 9; do echo x >&$fd && echo wrote; done"
        self.assertNotIn("wrote", self.sh(f"{{ {forge}; }} 2>/dev/null").stdout)


class Refusing(unittest.TestCase):
    """Without a sandbox, nothing runs."""

    def test_a_run_without_bubblewrap(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            mock.patch.object(sandbox.shutil, "which", return_value=None),
        ):
            with self.assertRaisesRegex(OSError, "not installed"):
                proc.run_capped(["touch", "ran"], Path(tmp), 5, 100, NONE, [])
            self.assertEqual(os.listdir(tmp), [])
            self.assertIn("not installed", sandbox.problem())

    def test_a_bubblewrap_that_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            fake = Path(tmp) / "bwrap"
            fake.write_text("#!/bin/sh\necho no namespaces >&2\nexit 1\n")
            fake.chmod(0o755)
            with mock.patch.object(sandbox.shutil, "which", return_value=str(fake)):
                self.assertIn("no namespaces", sandbox.problem())
                with self.assertRaisesRegex(OSError, "no namespaces"):
                    proc.run_capped(["true"], Path(tmp), 5, 100, NONE, [])

    def test_the_servers_do_not_start(self):
        for server in (explorer, explorer_service):
            err = io.StringIO()
            with (
                self.subTest(server=server.__name__),
                mock.patch.object(sandbox, "problem", return_value="no sandbox"),
                contextlib.redirect_stderr(err),
            ):
                self.assertEqual(server.main(["--mojo", sys.executable]), 1)
                self.assertIn("no sandbox", err.getvalue())


class CompilerReads(unittest.TestCase):
    def test_an_installation_and_the_python_it_links_to(self):
        with tempfile.TemporaryDirectory() as name:
            tmp = Path(name).resolve()
            real = tmp / "python-3.13.1" / "bin" / "python3.13"
            real.parent.mkdir(parents=True)
            real.touch()
            (tmp / "python-3.13").symlink_to("python-3.13.1")
            root = tmp / "mojo-ref"
            (root / "venv" / "bin").mkdir(parents=True)
            (root / "home").mkdir()
            link = tmp / "python-3.13" / "bin" / "python3.13"
            (root / "venv" / "bin" / "python").symlink_to(link)
            self.assertEqual(
                sandbox.compiler_reads(str(root / "mojo")),
                [root, tmp / "python-3.13", tmp / "python-3.13.1"],
            )

    def test_another_compiler_gives_only_itself(self):
        with tempfile.TemporaryDirectory() as tmp:
            mojo = Path(tmp) / "mojo"
            self.assertEqual(sandbox.compiler_reads(str(mojo)), [mojo])


if __name__ == "__main__":
    unittest.main()
