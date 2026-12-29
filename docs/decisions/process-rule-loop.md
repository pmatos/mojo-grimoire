# Current decisions: process, the rule loop

This page continues [process.md](process.md) with how the model learns a
feature of the language (ADR-2026-12-17-0750). The human ruled on
2026-12-17 that the confirmed rule is the specification: most of the
project is finding those rules, and the rest is what a written rule makes
possible, such as comparing two programs or generating new ones.

## A feature, its rule and its probes

A feature is a part of the language that one rule can govern: a
construct, such as `for` over a range, or a behaviour that crosses
constructs, such as the order in which an operation evaluates its
operands or when a value is destroyed. Its working files live in
`tests/sweep/FEATURE/`:

- `README.md` states the rule: first as a hypothesis, then as the rule
  that explains every recorded probe. It lists the settled features that
  the probes combine it with.
- `NAME.mojo` and `NAME.json` are the probes and the pinned compiler's
  result of each, recorded with `scripts/conformance.py record`, as the
  rest of the [probe sweep](conformance.md#the-probe-sweep) is.

`scripts/sweep.py` counts how many probes of a feature the model agrees
with, before and after a change. A probe on which they disagree is the
record of that disagreement; it needs no issue of its own, only its line
in a list of the sweep (see [the probe guard](#the-probe-guard)).

## The loop

1. **Probes.** Write the hypothesis, then probes that try to break it:
   each case the hypothesis distinguishes, its edges, and the feature
   inside and around each settled feature, such as a literal, a late
   getter, a call that returns a reference, a branch, a loop and `try`.
2. **Compiler.** Record every probe on the pinned compiler.
3. **Rule.** Rewrite the rule until it explains every result. A result no
   simple rule explains gets more probes around it, not an exception in
   the rule.
4. **Model.** Implement the rule once, in the module that owns it.
5. **Differential test.** Run `scripts/sweep.py` on the feature's
   folder, and generated programs that combine it with settled features
   ([the generated programs](conformance-generated.md)).

The feature is settled when they all agree and its rule is in the spec, as
prose and Lean. Its probes stay in `tests/sweep/FEATURE/`, where
[the probe guard](#the-probe-guard) keeps them agreeing. A disagreement in
step 5 refines the rule, back to step 3, or is a compiler bug with a
decision-log entry. The human ruled on 2026-12-25 that the probes need not
move into the suite.

Rejected: moving a settled feature's probes into the suite. CI already
checks every recorded probe on every PR, so the move protects nothing
more, and it kept the issues of finished features open.

## Issues and reviews

- One issue per feature, with the five steps as its checklist. New
  features come from the epic of language support, #2502. The probes that
  finished features left behind name #2501.
- The issue closes when its feature is settled: no `behind.json` of the
  sweep names the issue, and the rule is in the spec. A probe left behind
  because it needs another feature moves to that feature first: its line
  names that feature's issue, which must be open. A probe that breaks the
  feature's own rule keeps the issue open.
- A disagreement found in a review, in a fix or by a generator becomes a
  probe of the feature whose rule it breaks, recorded and committed to
  that feature's folder, and a line in that feature's issue. That reopens
  the feature. It is not a new issue. When no feature fits, say so in the
  issue of the work that found it, and propose the feature.
- A review judges what the PR changes. A disagreement that `main` shares
  is handled as above, and does not hold up the PR.
- An open issue that holds one disagreement is folded into its feature
  when an agent takes it: its program becomes a probe, and the issue is
  closed with a link to the feature's issue.
- A move of the pin records every probe again. A changed result
  reopens that feature only.

## The probe guard

Every recorded probe is a test of the model from the moment it is
recorded (ADR-2026-12-17-2055). The `probes` hook,
`scripts/sweep.py check`, runs in CI with the conformance suite and fails
when a probe disagrees with the compiler and no list of the sweep names
it, or when a listed probe agrees. Each entry names the probe and the
issue of its feature, as in `"operand-order/i1550": 1582`; a probe with
no recorded result is skipped.

The lists are `tests/sweep/behind.json` and a `behind.json` in any folder
of the sweep. A folder's own list names only probes of that folder, and
no probe is in two lists. A feature whose probes would push the shared
list past the size budget for text files keeps them in its own list, as
`raising/` does.

- The change that makes a probe agree takes it off the list.
- A probe joins the list only in the change that records its result, as
  a new probe is, or in a move of the pin. The `behind-list` hook,
  `scripts/conformance_lists.py`, compares the lists with `main`'s.
- The weekly run on the newest nightly builds the probes with the suite,
  and its report names a probe `sweep/FEATURE/NAME`.

## The compiler's source

The compiler at the pinned version is the judge. The Mojo docs are the
main guide to what to probe: they are what a person reads to learn the
language. For the syntax of the
language and the names it declares, such as the members of a type, read
the Mojo docs first, then, where they fall short, the compiler's source,
the standard library included. Semantics come only from probing the
compiler: every rule is one that generalizes over its recorded probes,
written in the language's terms, never a copy of the compiler's code. The
model is not a reimplementation of the compiler. The human ruled this on
2026-12-17, relaxing a ruling of the same day that kept the source
closed. A question that probes cannot settle still goes to the human as a
`human-ready` issue.

Rejected: never reading the source. Probes alone could not find members
that the docs leave out, such as the private members of `String`, which
the model must know to tell a real member from a missing one (#238).

Rejected: one issue per disagreement, ranked by a triage bar. The count
still grew with every discovery, and each fix stayed one program wide.
