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
function of its seed and its size: a seed names it for good. It has
two generators. `MojoGrimoireGen.Scalar` generates the scalar fragment:
`Int` and `Bool` variables, the operators, `print`, `if` and `else`, and
`while`, in one `main` (#294, #500). `MojoGrimoireGen.Full` generates the
whole subset (#501): up to three structs, each `@fieldwise_init` or with an
`__init__` of its own, copied implicitly, explicitly or not at all, with a
`__deinit__` that prints and getters and setters; `List[Int]` with
literals, `len`, `append`, indexing and copies; up to four functions, which
call only the ones declared before them, with `read`, `mut`, `var` and
`ref` parameters, and which return nothing, a value, or a reference to a
`ref` parameter; `ref` bindings, transfers `x^`, declarations without a
value that both branches of an `if` give one, and the statements of the
scalar fragment over every type. Each program draws which of these it may
use, as in swarm testing (Groce et al., ISSTA 2012).

A generator keeps a context of the variables in scope: whether each holds
a value, may change, is pinned by a reference or by its caller, or is read
through a reference, how many loops it is declared in, and how long a list
is at least. Within a statement it tracks what the statement has read and
what it has locked, passed `mut`, transferred or is assigning. So every
program is accepted by construction, and every program is built to be
defined:

- every loop is bounded by a counter of its own that only its last
  statement writes, at most 4 iterations and two loops deep, and moves
  only variables declared in it;
- `//` and `%` take a literal divisor from 2 to 9 or from -9 to -2, never
  `0` or `-1`;
- an operation on literals alone, which Mojo computes exactly as an
  `IntLiteral`, has a value within 62 bits;
- a constant index is below the length its list has on every path;
- calls are acyclic, so every program terminates;
- a loop's test reads no field (D-0015), and no struct is both
  `@fieldwise_init` and has an `__init__` (D-0016);
- `main` ends by printing every `Int` and `Bool` that its variables hold,
  in them or in their fields.

Every build checks 300 seeds of the scalar fragment and 200 of the whole
subset, and that the latter together use every construct above
([lean-model.md](lean-model.md#property-tests-on-generated-programs)).

## Defined programs and shrinking

A program is defined, `MojoGrimoireGen.defined`, when its printed text reads
back as itself, it is accepted, and its run finishes, or fails with an
index out of bounds, within the fuel `genFuel`. Only a defined program is
written out or kept while shrinking. A run that gets stuck is a
counterexample to soundness (#30), never a compiler bug.

`MojoGrimoireGen.shrink` takes, step by step, the first defined program one
step smaller that keeps a property: a statement, a declaration, a method,
a destructor or an argument removed, a block statement replaced by one of its blocks, an
expression by an operand or a literal nearer `0`. Because every candidate
must be defined, a shrunk disagreement cannot turn into a program whose
behaviour the compiler may choose, the trap that C-Reduce describes.

## The command

`mojo-grimoire`, built by `scripts/build-lean.sh`:

- `generate [--fragment F] --seed S --count N --out DIR` writes the
  programs of the seeds `S` to `S + N - 1` of the fragment `F`, `full`
  (the default) or `scalar`, as `DIR/F_SEED.mojo`, each with the outcome
  that the model predicts in `DIR/F_SEED.json`, in the format that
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
