# D-0016 in detail: a `@fieldwise_init` struct whose `__init__` takes a `mut` field

This page holds the programs and the evidence for
[D-0016](decision-log.md#d-0016-a-fieldwise_init-struct-whose-__init__-takes-a-mut-field-crashes-the-compiler-provisional).
The decision log keeps only the summary, so that it stays within the
file-size budget.

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-12-02
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Program: none in the suite; the reproducer and its variants are
  [below](#programs), and `#guard` tests
  in `lean/MojoGrimoireTest/Parse/FieldwiseRepeat.lean` pin them.
- Compiler: crashes, "Crash resolving decl body", when the explicit
  `__init__` repeats the fields' types with `mut`, and every field is an
  `Int`, a `Bool` or `None` ([detail](#compiler)).
- Model: accepts it as an overload of the synthesized initializer, since
  2026-12-17 (#1584). It rejected it as `duplicate` before.
- Classification: compiler bug, ruled by the human on 2026-12-02 (#423),
  provisional.
- Decision and rationale: Modular's own fix decides
  ([2026-12-17](#modulars-fix)). The nightly 1.4.0.dev2026121615 accepts the
  program as an overload, and the model follows it. That nightly also ranks
  the two initializers in another way; by the human's ruling, the model
  ranks them as the pin does until the pin moves, so `S(k)` of a variable
  departs from that nightly. The ruling of
  2026-12-02 had chosen "'S' has an explicitly declared fieldwise
  initializer", as the pin reports for `imm` and `var`
  ([evidence](#evidence)).
- Upstream report: not needed, since that nightly fixes the crash. The draft
  stays in [compiler-bugs/d0016.json](compiler-bugs/d0016.json) as a record,
  and is not filed.

## Programs

No suite program holds this shape: the pin crashes on it, so it has no
result to record. The `#guard` tests of
`lean/MojoGrimoireTest/Parse/FieldwiseRepeat.lean` pin the model's
verdict on each crashing shape below, an overload since 2026-12-17, and the shapes that the pin
rejects or accepts beside them. The suite holds the shapes that the pin
rejects, in `tests/conformance/rejected/fieldwise_init_*` and
`tests/conformance/order/type_*fieldwise_repeated*` (#449).

The reproducer:

```mojo
@fieldwise_init
struct S:
    var x: Int
    def __init__(out self, mut x: Int):
        self.x = 7

def main():
    var s = S(4)
    print(s.x)
```

## Compiler

These runs were made on 2026-12-02 with the pinned nightly
1.3.0.dev2026111905. `@fieldwise_init` synthesizes an initializer that
takes one `var` parameter per field, in the order of the fields. An
explicit `__init__` beside it, with `out self` and then one parameter per
field, of the field's type in order, whatever the names, gets:

| Its parameters' conventions | Field types | Pin |
|---|---|---|
| each `imm` or `var`, in any mix | any | "'S' has an explicitly declared fieldwise initializer" |
| each `imm` or `mut`, at least one `mut` | each `Int`, `Bool` or `None` | crashes |
| each `imm` or `mut`, at least one `mut` | another type among them, such as `List[Int]` or a struct | accepted as an overload |
| a `var` or a `ref` beside a `mut` | any | accepted as an overload |
| a `ref` among `imm` and `var` | any | accepted as an overload |

Each crash is "Crash resolving decl body" at the struct, in
`mlir::Attribute::getContext`, whether or not `main` constructs `S`. The
crashing shapes probed: `mut x: Int`, `mut b: Bool` and `mut n: None` for
one field; `(mut x: Int, mut y: Bool)`, `(mut x: Int, y: Bool)` and
`(x: Int, mut y: Bool)` for the fields `x: Int, y: Bool`; and
`(x: Int, mut y: Int, z: Int)` for three `Int` fields. Every other shape
in [compiler-bugs/d0016.json](compiler-bugs/d0016.json)'s `notes` builds.

The same frames also crash on `__init__(out self, x: Int) -> Int` in a
`@fieldwise_init` struct with the one field `x: Int`, where any other such
initializer gets "functions must not declare both an 'out' argument and a
return type". The ruling does not cover that shape; the model rejects it
as `invalidReturn`, and the entry's `notes` leave it to the human.

## Evidence

This is the evidence of 2026-12-02, which [Modular's fix](#modulars-fix)
has since replaced. It held that the fixed compiler reports "'S' has an
explicitly declared fieldwise initializer" for each crashing shape:
- a crash with no diagnostic cannot be intended;
- the same initializer with `imm` or `var` in place of `mut` is that
  error, for the same fields.

The pin's own rule does not settle every shape: it accepts
`(var x: Int, mut y: Bool)` and `mut xs: List[Int]` as overloads, where
`(var x: Int, y: Bool)` and `xs: List[Int]` are repeats. So a fixed
compiler that accepted the crashing shapes as overloads would fit those
probes too; the ruling chose the error, as #423 recommended.

So the human ruled on 2026-12-02 that this is a compiler bug (#423), and
that the message is `duplicate`, matched whole: until 2026-12-17 the model
rejected each crashing shape as `duplicate` (#449), and
[Modular's fix](#modulars-fix) then replaced that choice. The
rejected alternative was a new class for the message. The ruling is
provisional, until the human has discussed it with Modular. Record:
<https://github.com/pmatos/mojo-grimoire/issues/163#issuecomment-7273900396>.

The pin accepts as overloads the shapes beside the crashing ones, with a
`var` or a `ref` beside the `mut` one, or a field of another type, and so
does the fixed compiler: the model departs from the pin only where it
crashes.

The draft report, approved the same day, is stored in full in
`upstream.draft_text` of [compiler-bugs/d0016.json](compiler-bugs/d0016.json).

## Modular's fix

On 2026-12-17 the nightly 1.4.0.dev2026121615 (168a6a15) no longer crashes
on the reproducer, and accepts it at the default level and with `-O0`
(#1584). It takes the explicit `__init__` as an overload of the synthesized
one, as the pin does for a field of another type. With these lines added to
`main`:

```mojo
    var k = 4
    var t = S(k)
    print(t.x, k)
```

it prints `4`, then `7 4`: `S(4)` takes the synthesized initializer, and
`S(k)` of a variable takes the one that takes it `mut`. The other crashing
shapes listed [above](#compiler) are accepted too. The pin still crashes on
all of them.

That nightly also ranks the two initializers in another way than the pin
does, for shapes that the pin runs too. With the fields `x: Int` and
`xs: List[Int]` and an `__init__` that takes `mut x: Int, xs: List[Int]`,
`S(k, [1])` takes the synthesized initializer on the pin and prints `4 [1]`,
and takes the `mut` one on the nightly and prints `7 [7]`. The pin ranks the
synthesized initializer's `Int` or `Bool` parameter like `imm`, and the
nightly like `var`. The probes are on #1584.

The human ruled on 2026-12-17 to follow that nightly, since Modular has
chosen the behaviour, and to drop the draft report (#1584). The rejected
alternative was to keep `duplicate` until the pin moves. So the model now
takes each crashing shape as an overload. The same day the human ruled that
the model ranks the two initializers as the pin does, for every shape, until
the pin moves. So the reproducer with the lines above prints `4`, then
`4 4`. The rejected alternatives were the nightly's ranking for every shape,
which differs from the pin where it runs, and for the crashing shapes only,
which no compiler has. The `#guard` tests of
`lean/MojoGrimoireTest/Parse/FieldwiseRepeat.lean` pin that verdict for each
shape and the reproducer's output. No suite program holds them, since the pin
has no result to record.
