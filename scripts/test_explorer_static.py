"""Tests for the published explorer, scripts/explorer_static.py.
Run: python -m unittest discover -s scripts -p 'test_explorer*.py'"""

import json
import os
import stat
import tempfile
import unittest
from pathlib import Path

import explorer_static
from explorer_suite import Suite

HERE = Path(__file__).resolve().parent


def executable(path: Path, body: str) -> Path:
    path.write_text(body)
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


class TheExport(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        base = Path(cls.tmp.name)
        suite = base / "suite"
        (suite / "basics").mkdir(parents=True)
        (suite / "basics" / "hello.mojo").write_text('def main():\n    print("hi")\n')
        (suite / "basics" / "hello.json").write_text(
            json.dumps(
                {
                    "outcome": "finished",
                    "stdout": ["hi"],
                    "class": None,
                    "diagnostic": None,
                }
            )
        )
        (suite / "basics" / "unrecorded.mojo").write_text("def main():\n    pass\n")
        (suite / "basics" / "differs.mojo").write_text("def main():\n    print(1)\n")
        (suite / "basics" / "differs.json").write_text(
            json.dumps(
                {
                    "outcome": "finished",
                    "stdout": ["1"],
                    "class": None,
                    "diagnostic": None,
                }
            )
        )
        spec = base / "spec"
        spec.mkdir()
        (spec / "index.html").write_text("<title>Spec</title>")
        model = executable(base / "model", "#!/bin/sh\necho hi\n")
        cls.out = base / "site" / "explorer"
        cls.count = explorer_static.export(cls.out, model, spec, 2, Suite(suite))

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def read(self, rel: str):
        return json.loads((self.out / rel).read_text())

    def test_the_page_is_marked_and_its_files_are_beside_it(self):
        page = (self.out / "index.html").read_text()
        self.assertIn(explorer_static.STATIC_MARK, page)
        self.assertIn('src="ui/app.js"', page)
        self.assertTrue((self.out / "ui" / "app.js").is_file())
        self.assertFalse((self.out / "ui" / "index.html").exists())

    def test_the_get_answers(self):
        info = self.read("api/info.json")
        self.assertTrue(info["static"])
        self.assertEqual(info["levels"], ["default"])
        self.assertEqual(info["compiler"], explorer_static.pinned_compiler())
        self.assertEqual(self.read("api/spec.json")["base"], "..")
        names = [x["name"] for x in self.read("api/examples.json")]
        self.assertEqual(self.count, 3)
        self.assertEqual(
            sorted(names), ["basics/differs", "basics/hello", "basics/unrecorded"]
        )
        example = self.read("api/example/basics/hello.json")
        self.assertEqual(example["source"], 'def main():\n    print("hi")\n')
        self.assertEqual(example["recorded"]["stdout"], ["hi"])
        self.assertIn("title", self.read("api/entry/D-0002.json"))

    def test_run_answers_from_the_record_and_the_model(self):
        hello = self.read("api/run/basics/hello.json")
        self.assertTrue(hello["compiler"]["recorded"])
        self.assertEqual(hello["compiler"]["result"]["stdout"], ["hi"])
        self.assertEqual(hello["model"]["result"]["stdout"], ["hi"])
        self.assertEqual(hello["verdict"]["state"], "agree")
        self.assertNotIn("_result", hello["model"])
        self.assertEqual(
            self.read("api/run/basics/differs.json")["verdict"]["state"], "disagree"
        )
        unrecorded = self.read("api/run/basics/unrecorded.json")
        self.assertEqual(unrecorded["compiler"]["result"]["outcome"], "error")
        self.assertEqual(unrecorded["verdict"]["state"], "no-verdict")


class ThePage(unittest.TestCase):
    def test_a_page_with_no_charset_line_is_refused(self):
        with self.assertRaises(ValueError):
            explorer_static.static_page("<html></html>")

    def test_the_pinned_compiler(self):
        self.assertRegex(explorer_static.pinned_compiler(), r"^Mojo \d")


if __name__ == "__main__":
    os.chdir(HERE)
    unittest.main()
