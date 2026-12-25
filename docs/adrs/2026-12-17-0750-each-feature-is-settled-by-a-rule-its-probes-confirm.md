# Each feature is settled by a rule its probes confirm

Status: accepted; extended by ADR-2026-12-17-2055
Tier: direction; area: process

## Decision

The unit of work on the model is a feature of the language and the rule
that governs it, never one program on which the model and the compiler
disagree. Each feature goes through the rule loop
([process-rule-loop.md](../decisions/process-rule-loop.md)):

1. **Probes.** Guided by the Mojo docs, write the expected rule as a hypothesis, then a family of
   small programs in `tests/sweep/FEATURE/` that try to break it, alone
   and combined with features already settled.
2. **Compiler.** Record every probe on the pinned compiler.
3. **Rule.** State one rule, in plain words, that explains every recorded
   result. The rule comes from the probes, never from the compiler's
   source. For syntax and declared names, read the Mojo docs first, then
   the source, the standard library included.
4. **Model.** Implement the rule once, where it belongs, never as a case
   for one program.
5. **Differential test.** Run the feature's probes and generated programs
   that combine it with settled features against the compiler.

When they all agree and the rule is in the spec, as prose and Lean, the
feature is settled and its issue closes. Its probes stay in the sweep,
which CI checks on every change (ADR-2026-12-17-2055); the human ruled
this on 2026-12-25. A disagreement refines the rule (back to step 3) or is
a compiler bug (the decision log). A disagreement found later, in a review
or in other work, becomes a probe of the feature whose rule it breaks,
which reopens that feature; it is not a new issue. An issue tracks a
feature, never a single program. A move of the pin re-runs the probes of
every settled feature. The human ruled this on 2026-12-17.

## Why

On 2026-12-17, 428 of the 641 issues were gaps "found while" working on
another, about 1.06 new issues for each one closed, and 237 were open.
Reviews filed up to ten gaps per PR that `main` already had. Of the 97
open issues about ownership and order, about 50 follow from four rules:
the order of an operation's operands, destruction after the last use,
raising as a path out, and copy, move or borrow. The elaboration page
held 20 rules carrying 47 issue citations, so every new combination of
constructs broke the model again.

## Rejected alternatives

Moving a settled feature's probes into the suite was rejected: CI already
checks them in the sweep, and the move kept finished issues open.

One issue per disagreement with a triage bar was rejected: the count
still grows with every discovery, and fixes stay per program. Taking
rules from the compiler's source without probes was rejected: the spec
would copy the implementation, its bugs included, and change with every
nightly. Never reading the source was rejected too: the human ruled on
2026-12-17 that agents may read it, after the docs, for the syntax of the
language and the names it declares, since probes alone make syntax very
hard to learn; semantics still come from probes.
