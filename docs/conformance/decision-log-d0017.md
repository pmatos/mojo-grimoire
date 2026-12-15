# D-0017 in detail: a list element passed mutably beside the list passed `read`

This page holds the programs and the evidence for
[D-0017](decision-log.md#d-0017-a-list-element-passed-mutably-beside-its-read-list-is-accepted-provisional).
The decision log keeps only the summary, so that it stays within the
file-size budget.

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-12-04;
  resolved 2026-12-14 at the move to the nightly 1.4.0.dev2026121305 (#1392, #1395)
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Program: none in the suite ([reproducers](#programs)).
- Compiler: accepts `bump(xs[0], xs)`, the element `mut` or through a
  mutable-origin `ref`, the list `read`; the callee's read of the list
  misses its write at -O3, not at -O0 ([detail](#compiler)).
- Model: rejects the `mut` form; it cannot parse origin parameters yet.
- Classification: compiler bug, ruled by the human on 2026-12-04 (#557),
  provisional.
- Decision and rationale: the fixed compiler rejects both, as it does an
  array element beside its array
  ([evidence](#evidence)). The model must reject the
  `ref` form once it parses it (#557).
- Upstream report: none needed, since the nightly 1.4.0.dev2026121305
  fixes it ([detail](#resolved-at-the-move-to-140dev2026121305)).

## Programs

No suite program holds this shape: the pin accepts it, and the model
rejects it as the fixed compiler would, so a suite program would need a
`known.json` entry. The `#guard` tests of
`lean/MojoGrimoireTest/Check/RefExclusivity.lean` pin the model's
rejection of the `mut` form, beside a dying by-value argument too.

The reproducer, with `W` a struct of one field `n: Int`:

```mojo
@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int

def bump(mut w: W, xs: List[W]):
    w.n += 10
    print(xs[0].n)

def main():
    var xs: List[W] = [W(1), W(2)]
    bump(xs[0], xs)
    print(xs[0].n)
```

Its variants:
- the receiver form: `def bump(mut self, xs: List[W])` in `W`, called as `xs[0].bump(xs)`;
- through a struct: `bump(s.xs[0], s)` with `s` a struct whose field `xs`
  is the list, and `bump(mut w: W, s: S)`;
- through a `ref` with a mutable origin:
  `def bump[o: MutOrigin](ref [o] w: W, xs: List[W])`, and
  `def bump(ref [MutAnyOrigin] w: W, xs: List[W])`, with the same body.

## Compiler

These runs were made on 2026-12-04 with the pinned nightly
1.3.0.dev2026111905, `Mojo 1.3.0.dev2026111905 (a549e6a6)`.

| Program | Default level (-O3) | -O0 |
|---|---|---|
| the reproducer | `1`, `11` | `11`, `11` |
| the receiver form | `1`, `11` | `11`, `11` |
| through a struct | `1`, `11` | `11`, `11` |
| `ref [o] w` with `o: MutOrigin` | `1`, `11` | `11`, `11` |
| `ref [MutAnyOrigin] w` | `1`, `11` | `11`, `11` |

At the default level the callee's read of `xs[0]` misses the write it
has just made through `w`; at `-O0` it sees it. No copy is made: with a
`W` whose copy initializer prints `copy`, neither level prints it.

## Model

The model rejects the `mut` form, and its receiver and struct variants,
as `argumentExclusivity`. It cannot parse a `ref` with an origin
parameter yet, so it rejects the `ref` forms as syntax errors; once it
parses them it must reject them as `argumentExclusivity` too, which #557
tracks. A plain `ref w: W`, through which the callee may not write,
stays accepted beside the list passed `read`, as the pin accepts it:
`inspect(xs[0], xs)` prints `1 1` at both levels.

## Evidence

The fixed compiler rejects both forms as aliasing:
- the default level and `-O0` print different values for the same
  program, which no fixed compiler would do; the default level reads
  the list as though the element passed mutably could not alias it;
- the pin rejects the same call on an array element, `bump(a[0], a)`
  with `a: Array[W, 2]`, at both levels: "aliasing values passed mutably
  to 'w' argument and passed immutably to 'a' argument in 'bump' call",
  with the note "'origin_of(a)' value is passed through aliasing 'imm'
  argument 'a'";
- the pin also rejects an element of a list passed mutably beside the
  list passed mutably, and two elements of one list passed mutably.

So the human ruled on 2026-12-04 that this is a compiler bug (#557), for
an element passed `mut` and an element passed through a `ref` with a
mutable origin, each beside its list passed `read`, and that the fixed
compiler rejects both. The plain `ref` form stays accepted. The ruling is
provisional, until the human has discussed it with Modular.

## Resolved at the move to 1.4.0.dev2026121305

The nightly 1.4.0.dev2026121305 rejects the `mut` form, "aliasing
values passed mutably to 'w' argument and passed immutably to 'xs'
argument in 'bump' call", as the model does, and so are its receiver
form and its forms through a `ref` with a mutable origin (#1392, #1395).
The model's `#guard` tests pin the `mut` form; it does not parse origin
parameters yet (#557). A `ref`
parameter now promises read-only access, so an element passed to one
beside its list passed `read` is two immutable borrows, which the nightly
and the model accept.

## Upstream report

None needed, since the nightly 1.4.0.dev2026121305 fixes it. The draft
stays in [its record](compiler-bugs/d0017.json), unfiled.
