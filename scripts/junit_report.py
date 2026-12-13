"""Write the existing test runs as JUnit XML for Mergify Test Engine.

Only report case names, outcomes and timings. Diagnostics stay in the job log.
"""

import sys
import time
import xml.etree.ElementTree as ET
from pathlib import Path


class Report:
    def __init__(self, suite: str):
        self.suite = ET.Element("testsuite", name=suite)
        self.started = time.monotonic()

    def add(self, group: str, name: str, start: float, outcome: str = "") -> None:
        case = ET.SubElement(
            self.suite,
            "testcase",
            classname=group,
            name=name,
            time=f"{time.monotonic() - start:.6f}",
        )
        if outcome:
            ET.SubElement(case, outcome, message=f"{outcome} (see CI log)")

    def write(self, directory: str) -> None:
        if not directory or not len(self.suite):
            return
        self.suite.set("tests", str(len(self.suite)))
        self.suite.set("time", f"{time.monotonic() - self.started:.6f}")
        for tag, count in (
            ("failure", "failures"),
            ("error", "errors"),
            ("skipped", "skipped"),
        ):
            self.suite.set(count, str(len(self.suite.findall(f"testcase/{tag}"))))
        path = Path(directory) / (Path(self.suite.attrib["name"]).name + ".xml")
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            ET.ElementTree(self.suite).write(
                path, encoding="utf-8", xml_declaration=True
            )
        except OSError as error:
            print(f"Could not write test report: {error}", file=sys.stderr)
