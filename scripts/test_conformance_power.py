"""Tests how the recorder reads the failure of a negative integer power (#1331)."""

import unittest
from pathlib import Path

from conformance_compiler import NEGATIVE_POWER, failed_output

PROGRAM = Path("/x/a.mojo")
LINE = f"ABORT: Mojo/stdlib/std/simd.mojo:4117:18: {NEGATIVE_POWER}"


class NegativePower(unittest.TestCase):
    def test_the_last_line_is_the_reason_and_not_output(self):
        for prior in ((), ("before",), (LINE,)):
            with self.subTest(prior=prior):
                text = "\n".join((*prior, LINE)) + "\n"
                self.assertEqual(failed_output(text, PROGRAM), (prior, NEGATIVE_POWER))

    def test_similar_text_is_ordinary_output(self):
        for text in (
            LINE + "\nafter",
            "before " + LINE,
            LINE + "!",
            LINE.replace("ABORT:", "ERROR:"),
            LINE.replace("Mojo/stdlib/std/simd.mojo", "/x/a.mojo"),
            LINE.replace("4117", "0"),
            LINE.replace("negative", "large"),
        ):
            with self.subTest(text=text):
                self.assertEqual(
                    failed_output(text, PROGRAM), (tuple(text.splitlines()), None)
                )


if __name__ == "__main__":
    unittest.main()
