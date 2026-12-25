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
function of its seed, its size and the version of the generator: a change
of the generator gives most seeds another program, so a program worth
keeping is kept as text. It has two generators. `MojoGrimoireGen.Scalar` generates the scalar fragment:
`Int` and `Bool` variables, the operators, `print`, `if` and `else`, and
`while`, in one `main` (#294, #500). `MojoGrimoireGen.Full` generates the
whole subset (#501): one or two traits, with required, default and static
methods, the second of which may inherit the first; up to three structs,
which may conform to one and to `Writable`, each `@fieldwise_init` or with an
`__init__` of its own, copied implicitly, explicitly or not at all, with a
`__deinit__` that prints and getters and setters; the integer types of
every width, `Float64`, `Float32`, `Float16` and `BFloat16` (#1793), of
which a program draws up to three beside `Int`, with their operators,
conversions and bare literals; `String` in half of the programs (#1866),
wherever a number may stand, with literals, `String(e)`, `+`, `*`, `+=`,
comparisons, `if s` and `not s`, its length, `upper`, `lower`, `replace`,
`join`, `format`, padding, counts and tests of the text; lists of `Int`, of
one more of these types and of structs and tuples of the program, with
literals, `len`, `append`, indexing and copies; in half of the programs,
their slices `xs[a:b]` (#2046), as values, arguments, `Span` variables and
parameters and in loops, with elements read, assigned, filled and reversed
through them, and `extend`; in half of them, `min`, `max`, `abs`, `divmod`,
`pow`, `any`, `all`, `swap`, `sort` and loops over `reversed`, `enumerate` and
`zip`; in half of them, list comprehensions with a pattern and a test; in half of
them, one or two types `Dict[K, V]`, with literals, entries read, stored,
tested with `in` and taken out, joins, loops and comprehensions;
in half of them, compile-time code: constants of the file and of a function,
functions with numbers and `Bool`s in brackets, `comptime if` and
`comptime for`; `for` loops over ranges,
lists and literals, which bind an element by its name, with `var`, with
`ref` or by a pattern, and `break` and `continue` under an `if` in every
loop (#1866); in half of the programs, one or two types `Optional[T]`
(#1866), of a scalar, a tuple or a struct, held by variables, fields, tuples
and lists, with `Optional[T](e)`, a bare value, `None`, tests of all
spellings, `value()` read, assigned and passed as fields are, `take`,
`or_else`, `o[]` where it may raise, and comparisons; conditional
expressions `a if c else b` in half of the programs (#1866), of every type,
also as a place that a call borrows or changes or that a `ref` binds; one or two tuple types of one to three elements, numbers and `Bool`s or structs of the
program, with literals, elements read, assigned and passed as fields are,
comparisons, and patterns that take one apart, `var a, b = e`, `a, b = e`
and the swap `a, b = (b, a)`; `raise Error(…)` under an `if`, `try` with
`except`, `else` and `finally`, and functions, getters, setters and a
`main` declared `raises`; up to four functions, some with one or two type
parameters bounded by those traits and by `Copyable`, `Writable`,
`Movable` and `Deinitable`, which
call only the ones declared before them, with `read`, `mut`, `var` and
`ref` parameters, and which return nothing, a value, or a reference to a
`ref` parameter; in half of the programs, arguments by keyword (#2046), in
any order, `/` and `*` among the parameters, and the `sep` and `end` of
`print`; `ref` bindings, transfers `x^`, declarations without a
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

- every `while` is bounded by a counter of its own that only its last
  statement and the one before a `continue` write, and every `for` by a
  range of a few steps or by a list, which its body keeps as long as it is;
  loops nest two deep, and move only variables declared in them, or, before
  a `break`, in the loop around;
- `/`, `//` and `%` on integers take a literal divisor from 2 to 9 or from
  -9 to -2, never `0` or `-1`; `/` takes a negative one only when it
  divides a variable
  ([a compiler bug](../conformance/compiler-bugs/issue-1331-division-sign.json));
- a shift is by a literal count below the width of its type, and the
  exponent of `**` is a literal from 0 to 5;
- no floating-point number is converted to an integer, and the 8-bit
  floating-point types, on which builds disagree (#1028), are left out;
- an operation on literals alone, which Mojo computes exactly as an
  `IntLiteral`, has a value within 62 bits;
- a constant index is below the length its list has on every path;
- calls are acyclic, so every program terminates;
- `break` and `continue` stand under a test that reads a variable, and leave
  no `finally`; in the body of a `try` with a handler, the branch that ends
  with one raises nothing, since the model was behind on it when the
  generator was written (`e_handler_value_used_break` in `tests/sweep/finally/`);
- a loop's test reads no field (D-0015), and no struct is both
  `@fieldwise_init` and has an `__init__` (D-0016);
- a variable from outside a loop whose field the loop assigns is read
  after the loop (D-0018);
- a tuple literal inside an expression has an element that is no place,
  since the model builds a nested literal of places in its turn, and the
  compiler with the operands around it (`z_*` in `tests/sweep/tuples/`);
- an operation that may raise stands only where its error has a handler or
  a function declared `raises` to go to. After any step of a `try` body its
  handler may run, so there a variable holds a value only if the body never
  moves it. The module `MojoGrimoireGen.Full.Raising` names the shapes left
  out because the model is behind on them, and a `finally` holds no other
  one, since the compiler crashes on some
  ([a compiler bug](../conformance/compiler-bugs/issue-1593-nested-finally.json));
- a value of a type parameter is only moved, copied, printed and passed on,
  as its bound allows, and only the methods of its bound are called. The
  module `MojoGrimoireGen.Full.Traits` names what is left out because the
  model is behind on it;
- a test of an `if` that reads no variable is one of `Int`s and `Bool`s,
  and the left side of `and` and `or` reads one if the right side does,
  since the compiler takes for dead code what a constant rules out, and the
  model does not always (`u_const_*` in `tests/sweep/destruction/`);
- `Bool(x)` of a number is not written yet: the model rejected it beside a
  `Bool` literal in `and` and `or` until #346 (`o_or_bool_of` in
  `tests/sweep/literal-types/`);
- a loop gives a string from outside it only texts that no other string
  goes into, so that none doubles at each step; `format` has a literal for
  its template; and no element of a list joins that list (`join_own_element` in
  `tests/sweep/string-members/`);
- `o.value()` and `o.take()` stand only where the variable `o` holds a value
  on every path: after an assignment that gives it one, or under a test of
  it; a loop never empties an `Optional` from outside it that held one; and
  `o[]` stands for an `Int`, whose name in the error of an empty one the model
  had first (`c_empty_names` in `tests/sweep/optional/`);
- the test of a conditional expression reads a variable; an arm `x^` stands
  beside no place, where the compiler moves nothing
  ([a likely compiler bug](../conformance/compiler-bugs/issue-1753.json)); and
  an arm is `None` only where the type is written;
- a slice has bounds within the length its list has on every path, a list is
  changed itself only when no later statement reads a view of it, and a slice
  with a step is taken of a list alone;
- a function of the library or an iterator takes only the arguments on which
  the model has caught up: the module `MojoGrimoireGen.Full.Functions` names
  what is left out, with the probes that show it;
- a key that a dictionary may lack is read only where an error may be raised,
  and the other gaps are named in `MojoGrimoireGen.Full.Dicts`;
- compile-time code stays clear of three likely compiler bugs and two gaps of
  the model (`MojoGrimoireGen.Full.Comptime`);
- the arguments by keyword of a library function keep the order of its
  parameters, since the model leaves another order outside the subset where
  they have effects (`MojoGrimoireGen.Full.Keywords`);
- every function, `main` among them, ends by folding every number and
  `Bool` that its variables hold, in them or in their fields, into the
  checksum, and printing it, and prints the strings and floating-point
  numbers that they hold.

Every build checks 300 seeds of the scalar fragment and 200 of the whole
subset, and that the latter together use every construct above
([lean-model.md](lean-model.md#property-tests-on-generated-programs)).

## The checksum

As Csmith does, a generated program keeps a checksum of what it computes
(#502), so that a wrong value changes the output even when nothing
crashes. `main` declares an `Int` accumulator first, `var h: Int = 0`, and
every generated function takes it as its last parameter, `mut h: Int`.
A statement may fold an `Int` into it, `h = h * 31 + x`, which wraps as
`Int` does, another integer converted, `Int(x)`, or a `Bool`, as `1` or
`0` by an `if`. A floating-point number is printed instead, which shows
its exact value, where a conversion to `Int` would lose it. Every function ends by
folding in every value its variables hold and printing the checksum with
its name, `print("f1", h)`, so that the first line that differs locates
the difference; in the scalar fragment, which has no strings, `main`
prints it alone.

A destructor cannot reach `main`'s accumulator, since the subset has no
global variables. Instead, when a program draws destructors, every struct
has a `__deinit__` that prints the struct's name and its number and `Bool`
fields, so that when and in which order values are destroyed is part of
the output. With `--verbose`, a program prints each value before folding
it in, for the triage of a shrunk program.

## Rejected programs

`MojoGrimoireGen.Reject` turns an accepted generated program into one that
validation rejects, once for each class of rejection that
`tests/conformance/diagnostics.json` maps the compiler's errors to (#503):
a use after a move, a temporary passed as `mut`, a call with an argument
left out, a function that loses its `return`, an `__init__` that leaves a
field without a value, a struct that holds itself, a program without its
`main`, a call that two functions fit equally well, an empty literal with
no expected type (#128), and so on. A mutation changes a struct or a
function of the program where one fits, and
otherwise adds a few statements to the end of `main`, or a declaration of
its own when the program has none that fits, so that every class is
reached from every program. Every build checks the mutations of 40
programs, each read back from its text and rejected with its class, and
`scripts/test_conformance.py` checks that the classes of the mutations are
those of the patterns, each once, and that the Lean test's count of the
mutations is the number of classes (#868).

## Variants

`MojoGrimoireGen.Variants` makes programs that the model shows equivalent
to a generated one, with the same outcome, so that the compiler must agree
on all of them (#504). Deletions follow equivalence modulo inputs (Le,
Afshari and Su, PLDI 2014): a step of the shrinker that leaves the outcome
alone. EMI deletes the statements that a run never executes; the model's
run decides instead, which takes in those and others whose effect never
shows. Rewrites swap two statements of a block, compute an expression or
one of its operands first into a temporary, which splits it, and replace
a call in `main` of a function that returns nothing by its body. These
move last uses, and so destruction, which targets the compiler's
ownership pass. Every build checks the variants of 40 programs, and that
each kind is made.

## Defined programs and shrinking

A program is defined, `MojoGrimoireGen.defined`, when its printed text reads
back as itself, it is accepted, and its run finishes, or fails with an
index out of bounds or an error that leaves `main`, within the fuel
`genFuel`. Only a defined program is
written out or kept while shrinking. A run that gets stuck is a
counterexample to soundness (#30), never a compiler bug.

`MojoGrimoireGen.shrink` takes, step by step, the first defined program one
step smaller that keeps a property: a statement, a declaration, a method,
a destructor, an argument or a pattern that takes a tuple apart removed,
a block statement replaced by one of its blocks, an expression by an operand or a literal nearer `0`. Because every candidate
must be defined, a shrunk disagreement cannot turn into a program whose
behaviour the compiler may choose, the trap that C-Reduce describes.

## The command

`mojo-grimoire`, built by `scripts/build-lean.sh`:

- `generate [--fragment F] [--verbose] [--rejected] [--variants] --seed S
  --count N --out DIR` writes the programs of the seeds `S` to `S + N - 1` of the fragment
  `F`, `full` (the default) or `scalar`, as `DIR/F_SEED.mojo`, each with
  the outcome that the model predicts in `DIR/F_SEED.json`, in the format
  that
  `scripts/conformance.py` records, the model's class and run-time error
  names in place of the compiler's diagnostic. With `--rejected` it writes
  instead each seed's rejected programs, `DIR/CLASS_SEED.mojo`, one for
  each class, and with `--variants` each program's variants beside it,
  `DIR/F_SEED_KIND_I.mojo`. It exits with 1 when a seed gave no defined program, or a
  mutation was not rejected with its class.
- `shrink FILE --out DIR` writes the defined programs one step smaller than
  `FILE`, as `DIR/0000.mojo`, `DIR/0001.mojo`, …, in the shrinker's order,
  each with its outcome, so that a caller that runs the compiler can keep
  the first that still disagrees.

## The differential run

`scripts/conformance.py differ --mojo WRAPPER --seed S --count N`, with
`--fragment`, `--rejected`, `--variants`, `--jobs J` and `--out DIR` as
options, runs
where the compiler is installed (#292); no CI job runs it. The model's
executable writes the programs of the seeds, or their rejected mutations,
each with the model's outcome. The compiler builds each at the default
`-O3` and runs it, and the two outcomes are compared as `check` compares a
suite program. A disagreement is shrunk with `mojo-grimoire shrink`: the
first smaller program that the compiler still disagrees with in the same
way, by its outcome, its output or its class, takes its place, until none
does or 400 builds are spent. The shrunk program is then built at `-O0`,
and a disagreement that is gone there is reported as a compiler bug (#242).
A shrunk program whose text, without comments and blank lines, is that of
a suite program that `known.json` or a record of `compiler-bugs/` names is listed
with its entry and not reported again. Every other disagreement is written
to `DIR` (`differ-out` by default): the program, the shrunk one, and how
they disagree. `scripts/test_conformance_differ.py` tests the command
against stand-ins for the model and the compiler, `scripts/fake_model.py`
and `scripts/fake_mojo.py`.

A disagreement that a run finds becomes a probe of its feature
([the rule loop](process-rule-loop.md#issues-and-reviews)), and its shrunk
program joins the suite with the PR that fixes it. The human ruled on 2026-12-15
that random programs that find a bug are kept, and do not repeat a setup
that they share (#1427).

## Random statements

The programs above are accepted by construction, or break one rule on
purpose. Moving the pin to 1.4 (#1392) needed others: short statements that
mix errors, to show which one the compiler reports first, and valid ones
that show the order of evaluation and destruction. `MojoGrimoireGen.Statements`
makes them (#1427). Each kind is a table of snippets, such as
`print({I} {op} {E})`, whose holes other rows of the table fill. A statement
is a function of its kind and its seed, and stands alone in its kind's
setup, a template of `tests/conformance/generated/`: `errors` in
`error.template`, `runs` in `run.template`. Nothing makes a statement valid
or defined. Every build checks that each hole has rows to fill it, and that
400 seeds of each kind leave no hole open and repeat few statements.

`mojo-grimoire statements --kind errors|runs --seed S --count N` prints the
statements, one JSON string to a line. `scripts/conformance_statements.py`
compares them, where the compiler is installed; no CI job runs it:

- `fresh` runs new statements on the model and the compiler, and lists those
  that disagree. With `--base`, another build of the model runs them first,
  and only those whose result the change altered go to the compiler. With
  `--out` it writes the disagreements whose diagnostic has a class as a
  `.cases.json` file. Many
  disagreements have a known cause: compare them with the open gaps before
  filing one.
- `corpus` runs the model on the recorded statements below. With `--base`, it
  fails when the other build was right about one that this build has wrong.
  Run it on a change of the order of errors.
- `record` records the recorded statements again with the compiler. It
  replaces the corpus as a whole, and only when each has a class.

`tests/corpus/` holds about 31,800 rejected statements of the setup
`error.template` from the reviews of the move to 1.4, each with the class of
the compiler's first error. A file holds statements of one class, one to a
line, so they take 1.3 MB. They are no suite programs: no hook or CI job runs
them, and the model has 153 of them wrong (#1429).
