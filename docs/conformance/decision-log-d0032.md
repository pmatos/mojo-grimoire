# D-0032 in detail: a unit-step loop that crosses the signed limit

[D-0032](decision-log.md#d-0032-a-unit-step-loop-that-crosses-the-signed-limit-provisional)
applies when the fields of a one- or two-argument range have been
changed after construction. Both iterators stop on equality with
the end.

## Summary

- Date: 2026-12-16
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: [the two loops below](#affected-programs), checked as
  source by [Lean guards](../../lean/MojoGrimoireTest/Parse/RangeFields.lean).
  No suite program exhibits the divergence.
- Compiler: both loops finish without printing anything by default.
  At `-O0` and `-O1` each prints two lines.
- Model: both loops print `9223372036854775807` then `-9223372036854775808`.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7763586642)
  on 2026-12-16 (#239), provisional.
- Decision and rationale: advance by one with wrapping arithmetic
  until the current position equals the end. This agrees with
  [explicit iteration and the loop controls](#evidence).
- Upstream report: [local draft](compiler-bugs/d0032.json) awaiting human filing.

## Affected programs

The first example changes the starting point of a two-argument range.

```mojo
def main():
    var r=range(0,1)
    r.start=9223372036854775807
    r.end=-9223372036854775807
    for x in r: print(x)
```

In the one-argument form the position is called `curr`.

```mojo
def main():
    var r=range(1)
    r.curr=9223372036854775807
    r.end=-9223372036854775807
    for x in r: print(x)
```

All six builds of each program finished successfully on Linux x86-64.

| Build | Lines printed by either loop |
| --- | --- |
| `-O0`, `-O1` | `9223372036854775807` followed by `-9223372036854775808` |
| Default, `-O2`, `-O3`, `-D ASSERT=all` | None |

Setting the end to the signed minimum leaves just one element.

```mojo
def main() raises:
    var r = range(1)
    r.curr = 9223372036854775807
    r.end = -9223372036854775808
    for x in r: print(x)
    print(next(r), r.curr)
    print(List[Int](r))
```

Only `-O0` and `-O1` printed the loop's `9223372036854775807`.
All six builds then printed `9223372036854775807 -9223372036854775808`
and `[]`. The loop takes a copy, so the subsequent `next` reads the
original position and advances it to the end.

## Evidence

The wheel's commit is not public. The nearest public source is
`83397341b85f8cdef2a9770f47b7a42aeb239a2b` of `modular/modular`.
Both the [one-argument iterator](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/builtin/range.mojo#L51-L70)
and the [two-argument iterator](https://github.com/modular/modular/blob/83397341b85f8cdef2a9770f47b7a42aeb239a2b/Mojo/stdlib/std/builtin/range.mojo#L113-L132)
clamp the end at construction, test the current position for equality
with the end on each step and otherwise return the current position
while advancing by one. The writes in the examples take place after
the clamp. The first step wraps to the signed minimum. In the first
two examples one further step reaches the end.

For both forms in those examples, the following controls agree across
optimization levels.

- Replace the loop with `print(List[Int](r))`. The list contains
  `[9223372036854775807, -9223372036854775808]`.
- In a raising function, take two elements with `next(r)`. The
  [observations of the live cursor](https://github.com/pmatos/mojo-grimoire/issues/239#issuecomment-7761403877)
  show these elements in order. Interleaved length queries give 2,
  1 and 0. The ruling here concerns the traversal alone.
- Count the iterations and break only if the count reaches four.
  Both values print and the final count is 2. The break never runs.

The suite records the stable [loop](../../tests/conformance/ranges/unit_field_loop.mojo)
and [list and iterator](../../tests/conformance/ranges/unit_field_wrap.mojo)
controls. The three unbroken loops above have different outputs across
builds. Their Lean guards check the ruled output directly. None is
listed as a suite exception. A range constructed with three arguments,
even with stride 1, retains its directional stopping rule.
