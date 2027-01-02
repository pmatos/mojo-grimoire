# Decision log

Mojo has no written specification. The open-source Mojo compiler at the pinned
version is the reference, and the Lean model follows it (ADR-2026-11-15-1907).
This log records where the model departs from the compiler, and why.

A disagreement in which the model is wrong is a model bug. It is fixed, not
logged: the PR that fixes it says what changed, and the suite program that
found it keeps it fixed. The human ruled this on 2026-11-16.

Every departure is a **compiler bug**: the compiler is wrong, and the model
does exactly what the fixed compiler would do. Its entry says what that
behaviour is, gives the evidence for it, and links an upstream report when
there is one. There is no other kind of departure; the only other entries
record the moves of the Mojo pin, and rulings that were withdrawn, which keep
their number and say why. The human ruled out spec decisions on
2026-11-19 (ADR-2026-11-15-1907). A ruling is provisional until the human has
discussed it with Modular.

Every compiler bug that the human rules on also has a record, one file per
bug in [compiler-bugs/](compiler-bugs/README.md), which holds a minimal
reproducer and the state of its upstream report, so that it can be confirmed later on a
newer compiler. A likely bug that the human ruled a draft only has an
entry there too, and none here. Upstream reports are filed only by the human
([conformance.md](../decisions/conformance.md#upstream-reports)).

Each entry below is its heading, `### D-NNNN: <title>`, which
`scripts/conformance.py` looks for when `known.json` or a record of
`compiler-bugs/` cites the entry, and a short summary that links its
page, `decision-log-dNNNN.md`. The page holds the entry's fields and its
detail, so that this file stays within the file-size budget
(ADR-2026-11-15-1901) however many entries it lists (#853).

## Pinned reference

| Component | Version | Commit | Where it is pinned |
| --------- | ------- | ------ | ------------------ |
| Lean      | 4.36.0  | n/a    | `lean/lean-toolchain` |
| Mojo      | nightly 1.4.0.dev2026121305, which reports `Mojo 1.4.0.dev2026121305 (bc7fccf2)` | none public; source read at `83397341b85f8cdef2a9770f47b7a42aeb239a2b` of `modular/modular` | the version in `MojoGrimoire.referenceMojo`; the wheels and their sha256 in `scripts/install-mojo.sh` |

Each move of the Mojo pin gets an entry below.

## Entry template

Each entry follows [the template](decision-log-template.md).

## Entries

### D-0001: pin Mojo 1.2.0 as the reference

The reference was the commit of the tag `mojo/v1.2.0` until D-0007.
[The entry](decision-log-d0001.md).

### D-0002: a store into a list element after a call that grows the list

Compiler bug, ruled on 2026-11-16 (#57): `xs[0] = bump(xs)`, where
`bump` grows the list, stores into a stale buffer; the model locates the
element again once the value is evaluated. Retired on 2026-12-14 at the
move to the nightly 1.4.0.dev2026121305, which rejects the store as the
use of an invalidated reference; the human ruled that this is the
language (#1393, #1396).
[The entry](decision-log-d0002.md).

### D-0003: a variable that ends partly built is rejected (R, provisional)

Compiler bug, ruled on 2026-11-17 and its fixed behaviour on 2026-11-19
(#51), provisional: a struct variable whose fields are assigned one by one
is destroyed whole even when some were never assigned; the model rejects
one that may end partly built as `partiallyDestroyed`.
[The entry](decision-log-d0003.md).

### D-0004: `@fieldwise_init` inside a cycle of structs through a list

Compiler bug, ruled on 2026-11-18 (#47): `@fieldwise_init` on the struct
that holds the other in a cycle through a list is rejected as
non-'Deinitable'; the model accepts it, as it accepts the hand-written
initializer. Resolved on 2026-12-14 at the move to the nightly
1.4.0.dev2026121305, which compiles it (#1394).
[The entry](decision-log-d0004.md).

### D-0005: a list literal of any length but 1 that initializes an `Int`

Compiler bug, ruled on 2026-11-19 (#122) and resolved the same day: 1.2.0
accepted a list literal of any length where an `Int` is expected; the
nightly and the model reject it.
[The entry](decision-log-d0005.md).

### D-0006: a struct cycle through a list, rejected as non-'Deinitable'

Compiler bug, ruled on 2026-11-19 (#136), provisional: a struct cycle
whose edges are lists and arrays is rejected as non-'Deinitable'; the
model accepts every cycle with a list edge. Resolved on 2026-12-14 at
the move to the nightly 1.4.0.dev2026121305, which accepts them (#1394).
[The entry](decision-log-d0006.md).

### D-0007: pin the nightly 1.3.0.dev2026111905 as the reference

The reference was the nightly 1.3.0.dev2026111905, pinned on 2026-11-19
(#160), until D-0025.
[The entry](decision-log-d0007.md).

### D-0008: a range whose start and end lie 2^63 apart aborts (provisional)

Compiler bug, provisional. A wrapped distance can abort list construction
(#121, 2026-11-19) or give a wrong remaining length (#239, 2026-12-16).
The model builds the elements and gives the exact count when it fits in `Int`.
[The entry](decision-log-d0008.md).

### D-0009: an index of an `Int` other than 0 is ignored (provisional)

Compiler bug, ruled on 2026-11-20 (#127), provisional: `Int`'s subscripts
check no index; the model checks an index other than 0 as an array's of
length 1.
[The entry](decision-log-d0009.md).

### D-0010: one-element arrays compare equal beside a printing destructor (provisional)

Compiler bug, ruled on 2026-11-21 (#235), provisional: an optimized
build compares two one-element arrays as equal beside a printing
`__deinit__`; the model compares the elements. Resolved on 2026-12-14 at
the move to the nightly 1.4.0.dev2026121305, which compares the elements
(#1392).
[The entry](decision-log-d0010.md).

### D-0011: a getter-and-setter subscript that decides `and`/`or` calls its getter twice (provisional)

Compiler bug, ruled on 2026-11-20 and 2026-11-21 (#211), provisional: a
getter-and-setter subscript that decides `and` or `or` calls its getter
twice; the model calls it once.
[The entry](decision-log-d0011.md).

### D-0012: an assignment whose value is the target itself destroys the old value first (provisional)

Compiler bug, ruled on 2026-11-21 (#248), provisional: `o = o` destroys
the old value before it copies it; the model copies the value, then
destroys the old one.
[The entry](decision-log-d0012.md).

### D-0013: arrays of arrays of one-element arrays compare wrongly at -O3 (provisional)

Compiler bug, ruled on 2026-11-21 (#257), provisional: `-O3` compares
arrays of arrays of one-element arrays wrongly; the model compares the
elements. Resolved on 2026-12-14 at the move to the nightly
1.4.0.dev2026121305, which compares the elements (#1392).
[The entry](decision-log-d0013.md).

### D-0014: a wrong-length literal under a short-circuited `or` runs at -O1 and above (provisional)

Compiler bug, ruled on 2026-11-26 (#324), provisional: a wrong-length
literal under a short-circuited `or` runs at `-O1` and above; the model
rejects it, as `-O0` does.
[The entry](decision-log-d0014.md).

### D-0015: a `while` loop that reassigns what its test reads destroys values twice (provisional)

Compiler bug, ruled on 2026-12-01 (#398), provisional: a `while` body that
reassigns what only the loop test reads destroys each value twice; the
model destroys it once.
[The entry](decision-log-d0015.md).

### D-0016: a `@fieldwise_init` struct whose `__init__` takes a `mut` field crashes the compiler (provisional)

Compiler bug, ruled on 2026-12-02 (#423), provisional: a `@fieldwise_init`
struct whose explicit `__init__` takes the fields `mut` crashes the
compiler. The nightly 1.4.0.dev2026121615 accepts it as an overload, and
the human ruled on 2026-12-17 to follow it (#1584): the model takes it as
an overload of the synthesized initializer, ranked as the pin ranks the
shapes that it runs. It rejected it as `duplicate` until then.
[The entry](decision-log-d0016.md).

### D-0017: a list element passed mutably beside its `read` list is accepted (provisional)

Compiler bug, ruled on 2026-12-04 (#557), provisional: `bump(xs[0],
xs)`, the element `mut` and the list `read`, is accepted; the model
rejects the `mut` form. Resolved on 2026-12-14 at the move to the
nightly 1.4.0.dev2026121305, which rejects the `mut` form as aliasing
(#1392, #1395).
[The entry](decision-log-d0017.md).

### D-0018: a loop whose last use of a variable stores into a field destroys it each iteration (provisional)

Compiler bug, ruled on 2026-12-10 (#776, widened by #928), provisional:
a loop whose last use of a variable stores into a field destroys the
variable whole each iteration, and a field stored in a loop and again
after it is destroyed twice; the model destroys each value once.
[The entry](decision-log-d0018.md).

### D-0019: a list element built in place before a call that reads its list (provisional)

Compiler bug, ruled on 2026-12-10 (#453), provisional: `l[0] = f(l, b)`
destroys `l[0]` before `f` reads it through `l`; the model destroys the
old element when the new value is stored, after the call. Retired on
2026-12-14 at the move to the nightly 1.4.0.dev2026121305, which rejects
the call as aliasing its result; the human ruled that this is the
language (#1393, #1396).
[The entry](decision-log-d0019.md).

### D-0020: a struct local declared in a nested block and filled field by field crashes the compiler (provisional)

Compiler bug, ruled on 2026-12-10 (#793), provisional: a struct local
declared without a value inside a loop or `if` body and filled field by
field crashes the compiler; the model runs it.
[The entry](decision-log-d0020.md).

### D-0021: a field moved out before nested loops that only the inner loop refills is rejected (provisional)

Compiler bug, ruled on 2026-12-10 (#861), provisional: a field moved out
before two nested loops, stored again only in the inner one, is rejected
as consumed while used later; the model accepts it. Resolved on
2026-12-14 at the move to the nightly 1.4.0.dev2026121305, which accepts
them (#1392).
[The entry](decision-log-d0021.md).

### D-0022: a dying field is destroyed before a loop that reads it (provisional)

Compiler bug, ruled on 2026-12-10 (#898), widened on 2026-12-28 (#2460),
provisional: a field that dies on its own, in a value that dies field by
field or by an assignment after the loop, and that a loop reads last
through a sub-field, is destroyed before the loop; the model destroys it
after.
[The entry](decision-log-d0022.md).

### D-0023: a `deinit self` moved out whole on one rejoining branch is destroyed whole on the other (provisional)

Compiler bug, ruled on 2026-12-10 (#915), provisional: when one branch of
an `if` moves a `deinit self` out whole and the branches rejoin, the
compiler destroys it whole on the other path and runs `__deinit__`; the
model destroys its fields one by one.
[The entry](decision-log-d0023.md).

### D-0024: text after a one-line block is dropped (provisional)

Compiler bug, ruled on 2026-12-10 for deeper lines after `if` (#930) and on
2026-12-26 for all of it (#1600), provisional: what follows a one-line `if`,
`try`, `case` or nested `def`, on its line or on deeper ones, is accepted and
never run; the model rejects it, as the compiler does after a one-line `while`.
[The entry](decision-log-d0024.md).

### D-0025: move the pin to the nightly 1.4.0.dev2026121305

The reference is the nightly 1.4.0.dev2026121305, ruled on 2026-12-14
(#1392, #1393).
[The entry](decision-log-d0025.md).

### D-0026: rounding products in Float64 powers (withdrawn)

Not a compiler bug, the human ruled on 2026-12-22 (#1028). The last bits of
a fractional power change with optimization because the default build may
[contract](../decisions/semantics-numbers.md#one-rounding-or-two) a product
and a sum, as documented. With `--fp-mode contract=off` every build agrees
with the model. First ruled a compiler bug on 2026-12-16.
[The entry](decision-log-d0026.md).

### D-0027: overflow in local byte powers (provisional)

The human ruled this a compiler bug on 2026-12-16 (#1028). A local fourth
power or reciprocal of positive zero can saturate at `-O0`. The model
gives the NaN or infinity of the explicit arithmetic in those cases and
keeps the saturation of the stable examples. A program's power whose two
results differ stops outside the subset.
[The entry](decision-log-d0027.md).

### D-0028: subnormal values in BFloat16 powers (provisional)

The human ruled this a compiler bug on 2026-12-16 (#1028). Powers can lose a
subnormal input or result, or miss a negative base. The model preserves
representable subnormals and their sign. The square root of the negative
subnormal gives NaN.
[The entry](decision-log-d0028.md).

### D-0029: decimal literals in the exponent-only format (provisional)

The human ruled this a compiler bug on 2026-12-16 (#1028). The exponent
of `Float8_e8m0fnu(1.0)` changes with the build settings. The model
converts decimal literals through `Float32`, giving `2**0` here.
[The entry](decision-log-d0029.md).

### D-0030: direct conversions to BFloat16 (provisional)

The human ruled this a compiler bug on 2026-12-16 (#1028). A cast can
round twice or lose a subnormal when its input is a parameter or a loop
value. The model rounds the operand once, preserving signed subnormals.
A stored `Float32` supplies its already rounded value.
[The entry](decision-log-d0030.md).

### D-0031: rounding products in Float32 and Float64 remainders (withdrawn)

Not a compiler bug, the human ruled on 2026-12-22 (#1028). A remainder in a
loop can change with optimization or the other values printed because the
default build may [contract](../decisions/semantics-numbers.md#one-rounding-or-two)
its product and subtraction, as documented. With `--fp-mode contract=off`
every build agrees with the model. First ruled a compiler bug on 2026-12-16.
[The entry](decision-log-d0031.md).

### D-0032: a unit-step loop that crosses the signed limit (provisional)

The human ruled this a compiler bug on 2026-12-16 (#239). After writes
put a range's end behind its position, an optimized loop can omit all
the elements. The model visits each value up to the excluded end,
wrapping from `Int.MAX` to `Int.MIN`.
[The entry](decision-log-d0032.md).

### D-0033: a part of a returned reference taken by name (provisional)

The human ruled this a compiler bug on 2026-12-17 (#1589). The compiler
takes a part of a reference that a call returns to be the part of the
same name in the reference's origin. It can then destroy the value that
the reference points to before the reference's last use, and read it
after. The model takes such a part to lie anywhere in the origin: the
whole origin stays alive and is read where the part is read, and building
a value in place in the origin from such a part is rejected.
[The entry](decision-log-d0033.md).

### D-0034: a change inside the origin of a returned part (provisional)

The human ruled this a compiler bug on 2026-12-15 (#1404). The compiler
takes a reference that a call returns into a part of `w` to be `w`
itself, with the path below it taken by name. A change of the part that
really holds a list then leaves a reference into its elements valid, and
the program reads freed memory; two `mut` arguments may be the same list.
The model invalidates a reference into an element reached through such a
part when anything inside `w` changes, and rejects two arguments, one
`mut`, that may be the same place by origin.
[The entry](decision-log-d0034.md).

### D-0035: a span converted from a call result beside a `mut` argument (provisional)

The human ruled this a compiler bug on 2026-12-18 (#1628). The compiler
does not check a `mut` argument against a `StringSpan` converted from a
call result whose origin strictly contains the argument, or from a
reference bound to one. So it accepts `s.v.t += s.wt()` when `wt`
returns `self.v.t`, though it checks a plain `String` that a call
returns. The model reads the right operand of a String `+=` by origin,
and rejects such a call (`argumentExclusivity`).
[The entry](decision-log-d0035.md).

### D-0036: a `var` capture whose type is an associated type of a parameter (provisional)

Compiler bug, ruled on 2026-12-30 (#2504): the compiler
rejects `{var x}` where the type of `x` is `K.Item`; the model accepts it, as
both accept `{imm x}`.
[The entry](decision-log-d0036.md).

### D-0037: a list of functions as a default value or a constant (provisional)

Compiler bug, ruled on 2026-12-30 (#2504): a program
that calls an element of such a list crashes; the model gives the result, as
both do for an `Array` of functions.
[The entry](decision-log-d0037.md).

### D-0038: a `where` clause that is lost when the function is passed on (provisional)

Compiler bug, ruled on 2026-12-30 (#2504): a bound
`def[w: Int](Int) -> Int` takes a function with `where w > 0` and forgets the
clause; the model rejects the call, as with a `thin` type.
[The entry](decision-log-d0038.md).

### D-0039: a `lambda` that owns a value moved into it, given to a variable (provisional)

Compiler bug, ruled on 2026-12-30 (#2504): the compiler
rejects `var f = lambda {var xs^}: …` as an implicit copy; the model moves the
closure, a temporary, as both do for any other temporary.
[The entry](decision-log-d0039.md).

### D-0040: a `lambda` whose result names its parameter (provisional)

Compiler bug, ruled on 2026-12-30 (#2504): without `-> R`, a `lambda`
whose result has a type that names one of its brackets makes invalid code; the
model takes that type as the result, as if it were written.
[The entry](decision-log-d0040.md).

### D-0041: a function bounded by a `comptime` name given for a function type (provisional)

Compiler bug, ruled on 2026-12-30 (#2504): with
`comptime Shown = Writable & Copyable`, `def show[T: Shown](x: T)` does not fit
`def[T: Writable & Copyable](T)`; the model reads the name as what it names.
[The entry](decision-log-d0041.md).

### D-0042: a `lambda` without types for a function type given by a name (provisional)

Compiler bug, ruled on 2026-12-30 (#2504): with
`comptime Fold = def(Int, Int) thin -> Int`, an argument of type `Fold` does not
tell a `lambda` its types; the model reads the name as the type it names.
[The entry](decision-log-d0042.md).

### D-0043: a function with a function as its parameter given for a bound (provisional)

Compiler bug, ruled on 2026-12-30 (#2504): a function
with a parameter `g: def(Int) thin -> Int` in brackets does not fit a bound of
the same text; the model accepts it, as both do for a `thin` type.
[The entry](decision-log-d0043.md).

### D-0044: two unnamed parameters in a function type (provisional)

Compiler bug, ruled on 2026-12-30 (#2504): the type
`def[Int, Bool](Int) -> Int` is rejected as a second definition of the name `''`;
the model accepts any number of parameters with no name.
[The entry](decision-log-d0044.md).

### D-0045: `print` with `flush=True` changes the file (provisional)

The human ruled this a compiler bug on 2026-12-30 (#2509). `print` with
`flush=True` and a file that is open for writing moves the file's position
to its end and makes every later write append. In the model, `flush=True`
leaves the position and the append flag alone.
[The entry](decision-log-d0045.md).
