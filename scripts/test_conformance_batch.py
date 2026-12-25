"""Tests of scripts/conformance_batch.py, which builds many programs at once,
and of the commands that use it. They build with scripts/fake_mojo.py."""

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

import conformance_batch as batch
import conformance_nightly as nightly
from conformance import SWEEP, jobs_and_programs, levels, name_of, record
from conformance_compiler import Result

FAKE = str(Path(__file__).resolve().with_name("fake_mojo.py"))
MAIN = "def main():\n    pass\n"
A = {"outcome": "finished", "stdout": ["a"], "class": None, "diagnostic": None}
DONE = Result("finished", ("a",))
O0 = ("-O0",)


class Programs(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()

    def program(self, name: str, text: str = "", result: dict | None = A) -> Path:
        """A program that prints `a` and does what `text` says."""
        path = self.root / f"{name}.mojo"
        path.write_text(f"# PRINT a\n{text}{MAIN}")
        if result is not None:
            path.with_suffix(".json").write_text(json.dumps(result))
        return path

    def repeated(self, *programs: Path, size=8, flags=((), O0)) -> set[str]:
        found = batch.repeated(dict.fromkeys(programs, DONE), FAKE, flags, 2, size)
        return {p.stem for p in found}


class Fits(Programs):
    def test_only_a_finished_program_with_one_main_and_nothing_of_its_own(self):
        self.assertTrue(batch.fits(self.program("p"), DONE))
        self.assertFalse(batch.fits(self.program("p"), None))
        self.assertFalse(batch.fits(self.program("p"), Result("failed", ("a",))))
        self.assertFalse(batch.fits(self.program("p"), Result("rejected", ())))
        self.assertFalse(batch.fits(self.program("two", MAIN), DONE))
        flagged = self.program("flags", "# CompilationTarget\n")
        self.assertFalse(batch.fits(flagged, DONE))
        read = self.program("read")
        read.with_suffix(".input.json").write_text('{"stdin": "1"}')
        self.assertFalse(batch.fits(read, DONE))


class Repeated(Programs):
    def test_vouches_for_the_programs_that_print_the_same_lines(self):
        same = [self.program(f"p{n}") for n in range(20)]
        other = self.program("other", "# PRINT b\n")
        failed = self.program("failed", "# FAIL\n")
        self.assertEqual(
            self.repeated(*same, other, failed), {f"p{n}" for n in range(20)}
        )

    def test_each_level_must_repeat_the_result(self):
        self.assertEqual(self.repeated(self.program("p", "# LEVEL -O0 b\n")), set())

    def test_a_rejected_program_leaves_the_batch(self):
        programs = [self.program(f"p{n}") for n in range(6)]
        bad = [self.program(f"bad{n}", "# REJECT\n") for n in range(2)]
        self.assertEqual(self.repeated(*bad, *programs), {f"p{n}" for n in range(6)})

    def test_a_mistake_that_a_shared_build_does_not_see_counts(self):
        unused = self.program("unused", "# UNUSED\n")
        self.assertEqual(self.repeated(unused, self.program("p")), {"p"})

    def test_a_crash_takes_only_a_few_programs_along(self):
        programs = [self.program(f"p{n:02}") for n in range(16)]
        crash = self.program("crash", "# CRASH build\n")
        found = self.repeated(crash, *programs, size=17)
        self.assertNotIn("crash", found)
        self.assertGreaterEqual(len(found), 17 - batch.FEW)

    def test_a_build_that_times_out_vouches_for_nothing(self):
        with mock.patch.object(batch, "BUILD_TIMEOUT", 0):
            self.assertEqual(self.repeated(self.program("p")), set())

    def test_changed_files_count(self):
        old = Result("finished", ("a",), wrote=(("f.txt", "x"),))
        found = batch.repeated({self.program("p"): old}, FAKE, [()], 1)
        self.assertEqual(found, set())


class Blame(unittest.TestCase):
    def test_errors_before_notes_and_no_warnings(self):
        warning = "/t/batched_1.mojo:1:1: warning: unused\n"
        note = "/t/batched_2.mojo:3:4: note: called from here\n"
        library = "std/list.mojo:1:1: error: function instantiation failed\n"
        error = "/t/batched_3.mojo:3:4: error: no\n"
        self.assertEqual(batch.blamed(warning + library + note), {2})
        self.assertEqual(batch.blamed(warning + note + error), {3})
        self.assertEqual(batch.blamed(warning), set())


class Sample(unittest.TestCase):
    def test_the_turns_take_every_program_once(self):
        programs = {Path(f"p{n}") for n in range(47)}
        turns = [batch.sample(programs, t, 20) for t in range(100, 120)]
        self.assertEqual(set().union(*turns), programs)
        self.assertEqual(sum(map(len, turns)), 47)


class Commands(Programs):
    def run_command(self, command, *args: str) -> tuple[int, str]:
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            code = command(["--mojo", FAKE, *args], ruled={})
        return code, out.getvalue()

    def test_record_builds_alone_only_what_changed(self):
        same, moved = self.program("same"), self.program("moved", "# PRINT b\n")
        new = self.program("new", result=None)
        args = ("--batch", *map(str, (same, moved, new)))
        with mock.patch.object(batch, "sample", return_value=set()):
            code, out = self.run_command(record, *args)
        self.assertEqual(code, 0, out)
        self.assertNotIn(name_of(same) + ":", out)
        stdout = [
            json.loads(p.with_suffix(".json").read_text())["stdout"]
            for p in (same, moved, new)
        ]
        self.assertEqual(stdout, [["a"], ["a", "b"], ["a"]])

    def test_record_fails_when_the_sample_shows_a_change_that_a_batch_hides(self):
        hidden = self.program("hidden", "# ALONE b\n")
        with mock.patch.object(batch, "sample", side_effect=lambda same, _: same):
            code, out = self.run_command(record, "--batch", str(hidden))
        self.assertEqual(code, 1)
        self.assertIn("record every program again without --batch", out)

    def test_levels_builds_alone_only_what_a_batch_does_not_vouch_for(self):
        same = self.program("same", "# BATCHED x\n", A | {"stdout": ["a", "x"]})
        differs = self.program("differs", "# LEVEL -O1 b\n")
        code, out = self.run_command(levels, "--batch", str(same), str(differs))
        self.assertEqual(code, 1)
        self.assertIn("2 programs", out)
        self.assertIn("1 the same", out)
        self.assertIn("-O1: output", out)

    def test_a_directory_names_its_programs(self):
        _, chosen = jobs_and_programs([str(SWEEP / "literal")], 4)
        self.assertTrue(chosen)
        with self.assertRaises(ValueError):
            jobs_and_programs([str(self.root)], 4)


class Nightly(Programs):
    def share(self, programs: list[Path], *args: str) -> dict:
        out = self.root / "share.json"
        command = ["--mojo", FAKE, "--pin", FAKE, "--shard", "0/1", "--out", str(out)]
        with (
            mock.patch.object(nightly, "programs", side_effect=[programs, []]),
            redirect_stdout(io.StringIO()),
            redirect_stderr(io.StringIO()),
        ):
            self.assertEqual(nightly.run([*command, *args]), 0)
        return json.loads(out.read_text())

    def test_a_batch_that_disagrees_only_sends_the_program_to_its_own_build(self):
        noisy = self.program("noisy", "# BATCHED x\n")
        moved = self.program("moved", "# PRINT b\n")
        data = self.share([self.program("same"), noisy, moved], "--turn", "1")
        self.assertEqual([e["name"] for e in data["changed"]], [nightly.label(moved)])
        self.assertEqual(
            (data["programs"], data["batched"], data["sampled"], data["missed"]),
            (3, 1, 0, 0),
        )

    def test_the_sample_counts_what_a_batch_hides(self):
        hidden = self.program("hidden", "# ALONE b\n")
        self.assertEqual(self.share([hidden], "--turn", "1")["changed"], [])
        for args in (("--turn", "0"), ("--batch", "0")):
            data = self.share([hidden], *args)
            self.assertEqual(len(data["changed"]), 1)
            self.assertEqual(data["missed"], int("--turn" in args))


if __name__ == "__main__":
    unittest.main()
