#!/usr/bin/env python3
"""Compares the model with the compiler on random statements, fresh ones or
those of the corpus (docs/decisions/conformance-generated.md#random-statements).

Each statement is put alone into the setup of its kind, a template of
tests/conformance/generated/: `errors` shows which error comes first, `runs`
the order of evaluation and destruction.

Usage:
  scripts/conformance_statements.py fresh --kind errors|runs --seed S --count N
      [--head MODEL] [--base MODEL] [--mojo WRAPPER] [--jobs J] [--out FILE]
      The model writes the statements of the seeds S to S + N - 1 and runs
      each. With --mojo, the compiler runs them too. With --base, another
      build of the model runs them, and only those whose result differs
      between the builds go on. It lists each disagreement, or each
      difference when there is no --mojo, and writes the disagreements to
      FILE, a NAME.cases.json for the suite or the sweep.
  scripts/conformance_statements.py corpus [--head MODEL] [--base MODEL]
      [--jobs J] [FILE...]
      Runs the model on the statements of tests/corpus/, or of the FILEs, and
      counts those whose class of error is the compiler's. With --base, it
      lists those that the other build has right and this one does not.
  scripts/conformance_statements.py record --mojo WRAPPER [--jobs J] [FILE...]
      Records the class of the corpus's statements again, and writes the files
      anew. Run it when the pin moves.

The model is the build of lean/ unless --head names one. It exits with 1 when
`fresh` finds a disagreement, `corpus --base` a loss, or `record` a statement
that it cannot record, and with 2 when it could not run.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from conformance import MODEL, compare, load_patterns, run_model
from conformance_cases import EMPTY, assemble, dumps
from conformance_compiler import Result, build_at, wrapper_problem
from conformance_lists import ROOT, SUITE

CORPUS = ROOT / "tests" / "corpus"
TEMPLATES = {"errors": "error.template", "runs": "run.template"}
OUTSIDE = 3
SHARD = 19_000


def template(kind: str) -> str:
    return (SUITE / "generated" / TEMPLATES[kind]).read_text()


def results(kind: str, statements: list[str], run, jobs: int) -> list[Result]:
    """What `run` gives for the program of each statement."""
    text = template(kind)
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(jobs) as pool:

        def one(item: tuple[int, str]) -> Result:
            n, statement = item
            program = Path(tmp) / f"s{n}.mojo"
            program.write_text(assemble(text, [statement]))
            try:
                return run(program)
            except (subprocess.TimeoutExpired, OSError) as e:
                return Result("error", (), None, str(e))
            finally:
                program.unlink()

        return list(pool.map(one, enumerate(statements)))


def by_model(model: Path):
    return lambda program: run_model(program, model)


def by_compiler(mojo: str):
    patterns = load_patterns()
    return lambda program: build_at(program, mojo, patterns, ())


def brief(r: Result) -> str:
    if r.outcome == "rejected":
        return f"rejected {r.error_class}"
    return f"{r.outcome} {r.detail or list(r.stdout)}"


def shown(statement: str) -> str:
    return statement.replace("\n", " / ")


# --- fresh statements -----------------------------------------------------


def generate(model: Path, kind: str, seed: int, count: int) -> list[str]:
    """The different statements of the seeds, in order."""
    command = [str(model), "statements", "--kind", kind]
    command += ["--seed", str(seed), "--count", str(count)]
    made = subprocess.run(command, capture_output=True, text=True, check=False)
    if made.returncode != 0:
        raise ValueError(f"the model made no statements: {made.stderr.strip()}")
    return list(dict.fromkeys(json.loads(line) for line in made.stdout.splitlines()))


def cases(kind: str, rows: list[tuple[str, Result]]) -> str:
    """A cases file of the statements with the compiler's results."""
    listed = []
    for n, (statement, result) in enumerate(rows, 1):
        kept = {k: v for k, v in result.to_json().items() if EMPTY.get(k, ...) != v}
        listed.append(
            {"name": f"fresh_{kind}_{n:03}", "statements": [statement]} | kept
        )
    return dumps({"template": TEMPLATES[kind], "cases": listed})


def fresh(opts) -> int:
    if not (opts.mojo or opts.base):
        raise ValueError("fresh needs --mojo or --base to compare with")
    if opts.out and not opts.mojo:
        raise ValueError("--out needs --mojo, whose results it writes")
    statements = generate(opts.head, opts.kind, opts.seed, opts.count)
    rows = list(
        zip(
            statements,
            results(opts.kind, statements, by_model(opts.head), opts.jobs),
            strict=True,
        )
    )
    counts = Counter(statements=len(rows))
    read = [(s, r) for s, r in rows if r.exit_code != OUTSIDE]
    counts["outside the subset"] = len(rows) - len(read)
    if opts.base:
        old = results(opts.kind, [s for s, _ in read], by_model(opts.base), opts.jobs)
        changed = [
            (s, r, o)
            for (s, r), o in zip(read, old, strict=True)
            if (r.outcome, r.stdout, r.error_class)
            != (o.outcome, o.stdout, o.error_class)
        ]
        counts["differ from the base"] = len(changed)
        read = [(s, r) for s, r, _ in changed]
        if not opts.mojo:
            for s, r, o in changed:
                print(f"{shown(s)}: base {brief(o)}, head {brief(r)}")
    wrong = []
    if opts.mojo:
        real = results(
            opts.kind, [s for s, _ in read], by_compiler(opts.mojo), opts.jobs
        )
        for (s, r), c in zip(read, real, strict=True):
            if c.outcome == "error":
                counts["not built"] += 1
                print(f"{shown(s)}: the compiler failed: {c.detail}", file=sys.stderr)
            elif found := compare(c, r):
                wrong.append((s, c))
                print(f"{shown(s)}: {'; '.join(found)}")
        counts["disagree"] = len(wrong)
    if opts.out and wrong:
        opts.out.write_text(cases(opts.kind, wrong))
    print(", ".join(f"{v} {k}" for k, v in counts.items()))
    return 1 if wrong or counts["not built"] else 0


# --- the corpus -----------------------------------------------------------


def load(path: Path) -> tuple[str, list[str]]:
    """The class and the statements of a file of the corpus."""
    data = json.loads(path.read_text())
    if not isinstance(data.get("class"), str) or not data.get("statements"):
        raise ValueError(f"{path}: no class or no statements")
    return data["class"], data["statements"]


def files_of(chosen: list[Path]) -> list[Path]:
    files = chosen or sorted(CORPUS.glob("*.json"))
    if not files:
        raise ValueError("the corpus has no file")
    return files


def shards(error_class: str, statements: list[str]) -> list[str]:
    """The files of a class, each a statement to a line and within the budget."""
    out: list[str] = []
    head = f'{{"class": {json.dumps(error_class)}, "statements": [\n'
    block, size = [], 0
    for line in (json.dumps(s, ensure_ascii=False) for s in statements):
        if block and size + len(line.encode()) + 2 > SHARD:
            out.append(head + ",\n".join(block) + "\n]}\n")
            block, size = [], 0
        block.append(line)
        size += len(line.encode()) + 2
    return [*out, head + ",\n".join(block) + "\n]}\n"]


def corpus(opts) -> int:
    expected = [(s, c) for f in files_of(opts.files) for c, ss in [load(f)] for s in ss]
    statements = [s for s, _ in expected]
    head = results("errors", statements, by_model(opts.head), opts.jobs)
    right = [r.error_class == c for (_, c), r in zip(expected, head, strict=True)]
    print(f"{len(right)} statements: {sum(right)} agree, {right.count(False)} disagree")
    if not opts.base:
        return 0
    old = results("errors", statements, by_model(opts.base), opts.jobs)
    fixed = lost = 0
    for (s, c), r, o, ok in zip(expected, head, old, right, strict=True):
        was = o.error_class == c
        fixed += ok and not was
        if was and not ok:
            lost += 1
            print(f"lost: {shown(s)}: expected {c}, now {brief(r)}")
    print(f"against the base: {fixed} fixed, {lost} lost")
    return 1 if lost else 0


def record(opts) -> int:
    files = files_of(opts.files)
    statements = [s for f in files for s in load(f)[1]]
    found: dict[str, list[str]] = defaultdict(list)
    refused = []
    real = results("errors", statements, by_compiler(opts.mojo), opts.jobs)
    for s, r in zip(statements, real, strict=True):
        if r.outcome == "rejected" and r.error_class:
            found[r.error_class].append(s)
        else:
            refused.append(f"{shown(s)}: {brief(r)}")
    if refused:
        print("Nothing is written: take these statements out first", file=sys.stderr)
        print("\n".join(refused), file=sys.stderr)
        return 1
    if opts.files and len(opts.files) < len(list(CORPUS.glob("*.json"))):
        moved = sum(len(v) for v in found.values())
        print(f"{moved} statements checked; only a full run writes the corpus")
        return 0
    for f in files:
        f.unlink()
    for error_class, listed in sorted(found.items()):
        for n, text in enumerate(shards(error_class, sorted(listed)), 1):
            (CORPUS / f"{error_class}_{n:02}.json").write_text(text)
    print(", ".join(f"{len(v)} {k}" for k, v in sorted(found.items())))
    return 0


def parser() -> argparse.ArgumentParser:
    top = argparse.ArgumentParser(usage=__doc__)
    commands = top.add_subparsers(dest="command", required=True)
    for name in ("fresh", "corpus", "record"):
        p = commands.add_parser(name, usage=__doc__)
        p.add_argument("--jobs", type=int, default=4)
        if name != "record":
            p.add_argument("--head", type=Path, default=MODEL)
            p.add_argument("--base", type=Path)
        if name != "corpus":
            p.add_argument("--mojo", required=name == "record")
        if name != "fresh":
            p.add_argument("files", nargs="*", type=Path)
        else:
            p.add_argument("--kind", choices=TEMPLATES, required=True)
            p.add_argument("--seed", type=int, required=True)
            p.add_argument("--count", type=int, required=True)
            p.add_argument("--out", type=Path)
    return top


def main(argv: list[str]) -> int:
    opts = parser().parse_args(argv)
    if why := getattr(opts, "mojo", None) and wrapper_problem(opts.mojo):
        print(why, file=sys.stderr)
        return 2
    try:
        return {"fresh": fresh, "corpus": corpus, "record": record}[opts.command](opts)
    except (OSError, ValueError) as e:
        print(e, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
