# What is not Mojo is run, not modelled

Status: accepted
Tier: direction; area: semantics

## Decision

A Mojo program that calls Python runs in the model with a real Python, and one
that starts another program really starts it. The model covers the Mojo side:
what the checker accepts, what crosses the border, and when Mojo's own values
are made, moved and destroyed. It does not describe what Python or the other
program does and guarantees nothing about it.

So such a run depends on what they answer, as well as on the program and its
surroundings. Any other run stays a function of those two, and needs no Python
to be installed. No theorem says anything about the answers.

A Mojo program can therefore change real files and start real commands when the
model runs it. The explorer, which runs programs that people send it, runs them
in a sandbox (#2521).

The human ruled this on 2026-12-29 (#2518, #2519). It revises the ruling of
2026-12-23 that a run never asks the real system (ADR-2026-12-23-0720): the
model can do more now than it could then.

## Why

The model is a model of Mojo. The compiler does the same: it loads a Python and
calls it. GitHub's code search finds a call of `import_module` in about 3,200
public Mojo files, copies included, and no model here would ever hold the
modules that they import. Someone who wants Python code covered by the model can
have an agent write it again in Mojo.

## Rejected alternatives

Modelling Python's basic values and leaving the import of modules outside the
subset: a second language to keep right, and programs that import a module
would still not run.

A list, given to the run, of the commands it may start and their answers: the
run would stay predictable, but someone has to write the list, and Python and
other programs would follow two rules.

Leaving both outside the subset: Python is the feature the model lacks that
public programs use most.

Turning Python and other programs off in the explorer: the sandbox already
keeps a program from the machine it runs on.
