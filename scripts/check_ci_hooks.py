"""Checks that CI runs every pre-commit hook in exactly one job (ADR-2026-11-15-1903).

Every check is a hook of .pre-commit-config.yaml, and the workflows of
.github/workflows/ run them by id, one hook per command, in one fixed form:
`pre-commit run ID` or `pre-commit@VERSION run ID`, with the id right after
`run`. It fails when:

- a hook is run by no step, or by more than one;
- a hook of the `pre-commit` stage or one of the slow suite hooks runs
  outside ci.yml, whose jobs the gate needs;
- a step runs a hook that the config does not have, or runs pre-commit
  without an id right after `run`;
- a hook behind the gate runs without `--all-files`, or a hook that
  excludes the `pre-commit` stage runs without its own `--hook-stage`;
- a workflow, job or step sets SKIP, or a step's command does;
- ci.yml's job `pre-commit`, the required status check, is missing, is
  named otherwise, does not need every other job of ci.yml but
  `full-suite`, or does not run always, so that it fails when one of them
  failed, was cancelled or was skipped;
- ci.yml's job `full-suite`, the check that Mergify requires in its merge
  queue, is named otherwise than `Full suite`, does not need every suite
  job, or does not run always on a branch of the merge queue alone.

Usage: python scripts/check_ci_hooks.py [REPO]

When GITHUB_STEP_SUMMARY is set, it also lists each job's hooks there.
"""

import os
import re
import shlex
import sys
from itertools import pairwise
from pathlib import Path

import yaml

GATE = "pre-commit"
QUEUE_GATE, QUEUE_GATE_NAME = "full-suite", "Full suite"
QUEUE_IF = "always() && startsWith(github.head_ref, 'mergify/merge-queue/')"
WORKFLOWS = Path(".github/workflows")
CI = WORKFLOWS / "ci.yml"
SLOW_SUITE_HOOKS = {"lean-build", "spec", "conformance", "pinned-statements"}


def hook_stages(config: dict) -> dict[str, list[str]]:
    """Each hook id of the config, with the stages it runs in ([] for all)."""
    default = config.get("default_stages", [])
    return {
        hook["id"]: hook.get("stages", default)
        for repo in config.get("repos", [])
        for hook in repo.get("hooks", [])
    }


def gated_hook(hook: str, stages: list[str]) -> bool:
    return not stages or "pre-commit" in stages or hook in SLOW_SUITE_HOOKS


def commands(script: str) -> list[list[str]]:
    """The words of each command in `script` that runs pre-commit."""
    found = []
    for line in script.replace("\\\n", " ").splitlines():
        try:
            words = shlex.split(line, comments=True)
        except ValueError:
            words = line.split()
        for i, word in enumerate(words):
            if re.fullmatch(r"pre-commit(@\S+)?", word.split("/")[-1]):
                found.append(words[i + 1 :])
    return found


def sets_skip(env) -> bool:
    return isinstance(env, dict) and "SKIP" in env


def workflow_problems(name: str, workflow: dict, stages: dict, runs: dict) -> list[str]:
    """What is wrong in one workflow; adds each hook it runs to `runs`, as
    hook id -> the jobs that run it."""
    found = []
    if sets_skip(workflow.get("env")):
        found.append(f"{name} sets SKIP")
    for job_id, job in (workflow.get("jobs") or {}).items():
        where = f"{name}, job {job_id}"
        if sets_skip(job.get("env")):
            found.append(f"{where} sets SKIP")
        for step in job.get("steps") or []:
            if sets_skip(step.get("env")):
                found.append(f"{where} sets SKIP in a step")
            script = step.get("run") or ""
            if re.search(r"\bSKIP=", script):
                found.append(f"{where} sets SKIP in a command")
            for words in commands(script):
                if not words or words[0] != "run":
                    continue
                if len(words) < 2 or words[1].startswith("-"):
                    found.append(f"{where} runs pre-commit with no hook id after `run`")
                    continue
                hook = words[1]
                if hook not in stages:
                    found.append(f"{where} runs {hook}, which is not a hook")
                    continue
                runs.setdefault(hook, []).append(where)
                hook_stages = stages[hook]
                if gated_hook(hook, hook_stages) and "--all-files" not in words:
                    found.append(f"{where} runs {hook} without --all-files")
                if hook_stages and "pre-commit" not in hook_stages:
                    pairs = pairwise(words)
                    stage = next((b for a, b in pairs if a == "--hook-stage"), None)
                    if stage not in hook_stages:
                        found.append(
                            f"{where} runs {hook} without --hook-stage and one of"
                            f" its stages, {', '.join(hook_stages)}"
                        )
    return found


def job_needs(job: dict) -> list[str]:
    needs = job.get("needs") or []
    return [needs] if isinstance(needs, str) else needs


def gate_problems(ci: dict) -> list[str]:
    jobs = ci.get("jobs") or {}
    gate = jobs.get(GATE)
    if gate is None:
        return [f"ci.yml has no job {GATE}, the required status check"]
    found = []
    if gate.get("name", GATE) != GATE:
        found.append(f"ci.yml's job {GATE} is named {gate['name']!r}, not {GATE!r}")
    suites = set(jobs) - {GATE, QUEUE_GATE}
    missing = sorted(suites - set(job_needs(gate)))
    if missing:
        found.append(f"ci.yml's job {GATE} does not need {', '.join(missing)}")
    if "always()" not in str(gate.get("if", "")):
        found.append(
            f"ci.yml's job {GATE} does not run always: if: ${{{{ always() }}}}"
        )
    queue = jobs.get(QUEUE_GATE)
    if queue is not None:
        if queue.get("name") != QUEUE_GATE_NAME:
            found.append(
                f"ci.yml's job {QUEUE_GATE} is named {queue.get('name')!r},"
                f" not {QUEUE_GATE_NAME!r}"
            )
        missing = sorted(suites - set(job_needs(queue)))
        if missing:
            found.append(
                f"ci.yml's job {QUEUE_GATE} does not need {', '.join(missing)}"
            )
        if str(queue.get("if", "")) != f"${{{{ {QUEUE_IF} }}}}":
            found.append(
                f"ci.yml's job {QUEUE_GATE} does not run as if: ${{{{ {QUEUE_IF} }}}}"
            )
    return found


def problems(repo: Path) -> tuple[list[str], dict[str, list[str]]]:
    config = yaml.safe_load((repo / ".pre-commit-config.yaml").read_text())
    stages = hook_stages(config)
    found, runs = [], {}
    paths = sorted((repo / WORKFLOWS).glob("*.y*ml"))
    for path in paths:
        workflow = yaml.safe_load(path.read_text()) or {}
        name = str(path.relative_to(repo))
        found += workflow_problems(name, workflow, stages, runs)
        if path.name == "ci.yml":
            found += gate_problems(workflow)
    if repo / CI not in paths:
        found.append(f"{CI} is missing")
    for hook, its_stages in stages.items():
        where = runs.get(hook, [])
        if not where:
            found.append(f"no CI job runs the hook {hook}")
        elif len(where) > 1:
            found.append(f"the hook {hook} runs more than once: in {'; '.join(where)}")
        elif gated_hook(hook, its_stages) and not where[0].startswith(f"{CI}, "):
            found.append(
                f"the hook {hook} runs in {where[0]}, not in a job of ci.yml"
                " that the gate needs"
            )
    return found, runs


def summary(runs: dict[str, list[str]]) -> str:
    jobs: dict[str, list[str]] = {}
    for hook, where in runs.items():
        jobs.setdefault(where[0], []).append(hook)
    lines = ["### The hooks that each job runs", ""]
    lines += [
        f"- {job}: {', '.join(f'`{h}`' for h in hooks)}" for job, hooks in jobs.items()
    ]
    return "\n".join(lines) + "\n\n"


def main(argv: list[str]) -> int:
    repo = Path(argv[0]) if argv else Path(".")
    found, runs = problems(repo)
    for problem in found:
        print(f"ci-hooks: {problem}", file=sys.stderr)
    if found:
        return 1
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        text = summary(runs)
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write(text)
        print(text, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
