# Current decisions: generated programs

This page continues [conformance.md](conformance.md) with the programs that
the model generates to test itself and the compiler, in the manner of
Csmith (#493). The human ruled on 2026-12-03 that the generator is written
in Lean, on Plausible (ADR-2026-11-15-1905), and replaces the Python
generator that #292 first described.

## The generator

`MojoGrimoireGen` generates programs from the model's syntax, as the
parser reads them before inference, so that the printer writes each back
as its source ([lean-model.md](lean-model.md#the-printer)). A program is a
function of its seed and its size: a seed names it for good. Today it
generates the scalar fragment, `MojoGrimoireGen.Scalar`: `Int` and `Bool`
variables, the operators, `print`, `if` and `else`, and `while`, in one
`main` (#294, #500). It keeps a context of the variables in scope and
whether each holds a value, so that every program is accepted by
construction, and builds every program to be defined:

- every loop is bounded by a counter of its own that only its last
  statement writes, at most 4 iterations and two loops deep;
- `//` and `%` take a literal divisor from 2 to 9 or from -9 to -2, never
  `0` or `-1`;
- an operation on literals alone, which Mojo computes exactly as an
  `IntLiteral`, has a value within 62 bits;
- `main` ends by printing every variable that holds a value.

Every build checks 300 seeds
([lean-model.md](lean-model.md#property-tests-on-generated-programs)).

## Defined programs and shrinking

A program is defined, `MojoGrimoireGen.defined`, when its printed text reads
back as itself, it is accepted, and its run finishes, or fails with an
index out of bounds, within the fuel `genFuel`. Only a defined program is
written out or kept while shrinking. A run that gets stuck is a
counterexample to soundness (#30), never a compiler bug.

`MojoGrimoireGen.shrink` takes, step by step, the first defined program one
step smaller that keeps a property: a statement, a declaration or an
argument removed, a block statement replaced by one of its blocks, an
expression by an operand or a literal nearer `0`. Because every candidate
must be defined, a shrunk disagreement cannot turn into a program whose
behaviour the compiler may choose, the trap that C-Reduce describes.

## The command

`mojo-grimoire`, built by `scripts/build-lean.sh`:

- `generate --seed S --count N --out DIR` writes the programs of the seeds
  `S` to `S + N - 1` as `DIR/scalar_SEED.mojo`, each with the outcome that
  the model predicts in `DIR/scalar_SEED.json`, in the format that
  `scripts/conformance.py` records, the model's class and run-time error
  names in place of the compiler's diagnostic. It exits with 1 when a seed
  gave no defined program.
- `shrink FILE --out DIR` writes the defined programs one step smaller than
  `FILE`, as `DIR/0000.mojo`, `DIR/0001.mojo`, …, in the shrinker's order,
  each with its outcome, so that a caller that runs the compiler can keep
  the first that still disagrees.

Generated programs are not committed. A disagreement that a run finds
becomes an issue, and its shrunk program joins the suite with the PR that
fixes it.
