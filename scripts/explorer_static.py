#!/usr/bin/env python3
"""The explorer as static files, for the published site beside the spec
(docs/decisions/conformance-explorer.md#the-published-explorer).

Usage:
  scripts/explorer_static.py OUT [--model EXE] [--spec DIR] [--jobs N]
                              [--service URL]
      Writes the explorer's page to OUT, with the answers of its GET API as
      JSON files under OUT/api/, and for each suite program the answer that
      Run gives for it, from its recorded compiler result and a run of the
      model now. The spec is the rendered one at DIR (docs/spec/_out/html-multi
      unless --spec says), and the page links into it at ../, so OUT belongs
      in DIR's parent site as DIR/explorer. The model is EXE, by default
      lean/.lake/build/bin/mojo-grimoire; N runs of it at once (4).

      With --service URL, the page sends Run and Sweep to the run service
      at URL (scripts/explorer_service.py) for any program, and offers
      every level and the fuel.

Nothing here runs a program that a visitor writes. Without a service the
page runs only the suite's programs, and only as they were when the site
was built. A program that is not one of them, or a level other than the
default, is answered with how to start the local explorer,
scripts/explorer.py.
"""

from __future__ import annotations

import argparse
import html
import json
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import explorer_run as run
import explorer_spec as spec
from conformance import MODEL, ROOT, model_result
from conformance_compiler import Result
from explorer import SPEC, UI, model_info, stale_model
from explorer_suite import Example, Suite

# The page's address of the spec, relative to the explorer's own.
SPEC_BASE = ".."
INSTALL_MOJO = ROOT / "scripts" / "install-mojo.sh"
STATIC_MARK = '<meta name="explorer-mode" content="static">\n'
UNRECORDED = {
    "outcome": "error",
    "stdout": [],
    "class": None,
    "diagnostic": "the suite has no record of this program",
}
VERSION_LINE = re.compile(r'^readonly version_line="([^"]+)"$', re.MULTILINE)


def pinned_compiler(script: Path = INSTALL_MOJO) -> str:
    """The version line of the compiler that the suite's records come from."""
    m = VERSION_LINE.search(script.read_text())
    return m.group(1) if m else "unknown"


def static_page(page: str, service: str | None = None) -> str:
    """The page, marked as the published copy, which app.js reads, with
    the address of the run service when there is one."""
    charset = '<meta charset="utf-8">\n'
    if charset not in page:
        raise ValueError("the explorer's page has no charset line to mark")
    mark = STATIC_MARK
    if service:
        mark += f'<meta name="explorer-service" content="{html.escape(service)}">\n'
    return page.replace(charset, charset + mark, 1)


def recorded_compiler(example: Example) -> dict:
    """The compiler's pane for a suite program: its record, with no build."""
    result = example.expected
    return {
        "flags": [],
        "build": None,
        "run": None,
        "diagnostics": [],
        "recorded": True,
        "result": result.to_json() if result else UNRECORDED,
    }


def run_model(program: Path, model: Path, timeout: float) -> dict:
    """The model's pane for a suite program, as `run_on_model` gives it.
    The suite's programs are the repository's own, so the model runs
    directly, without the local explorer's limits and reaper, whose start
    of a process costs more than the model's run."""
    start = time.monotonic()
    report: dict = {"position": None, "decl": None}
    try:
        proc = subprocess.run(
            [str(model), str(program)],
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        result = Result("error", (), None, f"timed out: {model} (the model)")
        proc = None
    seconds = round(time.monotonic() - start, 3)

    def shown(text: str) -> str:
        return text.replace(str(program), run.PROGRAM)

    if proc is not None:
        stdout, stderr = shown(proc.stdout), shown(proc.stderr)
        result = model_result(proc.returncode, stdout, stderr)
        report.update(run._model_position(stderr))
    else:
        stdout = stderr = ""
    report["step"] = {
        "exit": proc.returncode if proc else None,
        "seconds": seconds,
        "stdout": stdout,
        "stderr": stderr,
        "timed_out": proc is None,
        "overflowed": False,
    }
    report["result"] = run._result_json(result)
    report["_result"] = result
    return report


def answer_for(suite: Suite, example: Example, model: Path, timeout: float) -> dict:
    """What Run answers for a suite program at the default level."""
    modelled = run_model(example.path, model, timeout)
    answer = {
        "level": "default",
        "compiler": recorded_compiler(example),
        "model": run._public(modelled),
        "suite": suite.describe(example),
    }
    if example.expected:
        answer["verdict"] = run.verdict(
            example.expected, modelled["_result"], example.known
        )
    else:
        answer["verdict"] = {
            "state": "no-verdict",
            "problems": ["the suite has no compiler record of this program"],
        }
    return answer


def write_json(path: Path, data) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, separators=(",", ":")))


def export(
    out: Path,
    model: Path,
    spec_dir: Path,
    jobs: int,
    suite: Suite | None = None,
    service: str | None = None,
) -> int:
    """Writes the static explorer to `out`; the number of suite programs."""
    suite = suite or Suite()
    index = spec.build_index(spec_dir)
    tokens = spec.load_tokens(UI / "tokens.json")
    warnings = index.warnings + spec.check_tokens(tokens, index) + stale_model(model)
    if out.exists():
        shutil.rmtree(out)
    shutil.copytree(UI, out / "ui")
    (out / "ui" / "index.html").unlink()
    (out / "index.html").write_text(
        static_page((UI / "index.html").read_text(), service)
    )
    api = out / "api"
    info = {
        "static": True,
        "model": model_info(model),
        "compiler": pinned_compiler(),
        "spec": {"available": index.root is not None, "commit": index.commit},
        "levels": ["default", *run.SWEEP_LEVELS] if service else ["default"],
        "service": service,
        "warnings": warnings,
    }
    write_json(api / "info.json", info)
    write_json(api / "spec.json", spec.spec_payload(tokens, index, SPEC_BASE))
    write_json(api / "examples.json", suite.listing())
    for name, example in suite.examples.items():
        write_json(
            api / "example" / f"{name}.json",
            {**suite.describe(example), "source": example.path.read_text()},
        )
    for entry_id in suite.entries:
        write_json(api / "entry" / f"{entry_id}.json", suite.entry(entry_id))

    timeout = run.Limits().model
    examples = list(suite.examples.values())

    def one(example: Example) -> None:
        write_json(
            api / "run" / f"{example.name}.json",
            answer_for(suite, example, model, timeout),
        )

    with ThreadPoolExecutor(jobs) as pool:
        for _ in pool.map(one, examples):
            pass
    return len(examples)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("out", type=Path)
    parser.add_argument("--model", type=Path, default=MODEL)
    parser.add_argument("--spec", type=Path, default=SPEC)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument(
        "--service", default=None, help="the run service's https:// address, if any"
    )
    args = parser.parse_args(argv)
    if not args.model.is_file():
        print(f"no model at {args.model}; run scripts/build-lean.sh", file=sys.stderr)
        return 1
    service = (args.service or "").rstrip("/") or None
    if service and not service.startswith("https://"):
        print("--service must be an https:// address", file=sys.stderr)
        return 2
    count = export(args.out, args.model, args.spec, max(1, args.jobs), service=service)
    print(f"wrote the explorer, with {count} suite programs, to {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
