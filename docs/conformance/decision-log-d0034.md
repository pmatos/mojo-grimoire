# D-0034 in detail: a change inside the origin of a returned part

[The D-0034 ruling](decision-log.md#d-0034-a-change-inside-the-origin-of-a-returned-part-provisional)
makes a reference that a call returns into a part of `w` lie anywhere in
`w`, as the call's signature says, when it decides which changes
invalidate a reference into an element and which arguments clash.

## Summary

- Date: 2026-12-15, the model changed on 2026-12-17
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: `ownership/returned_part_change_*`,
  `ownership/returned_part_mut_same_list`,
  `ownership/returned_part_mut_other_list`,
  `ownership/returned_part_mut_array_element`,
  `ownership/by_origin_mut_read_*`, `ownership/returned_part_mut_sibling`
  and five cases of `order/int_element_index_1`, which `known.json` lists
  under D-0034.
- Compiler: takes a reference returned by `f(w)` to be `w` itself, and a
  path below it to be the path of the same name in `w`. A change of the
  part that really holds a list leaves a reference into its elements
  valid, and the program reads freed memory. Two arguments through the
  reference and through `w` clash only when their names do.
- Model: a reference into an element of a list reached through such a
  reference is invalidated by a change of anything inside `w`, and by a
  change made through another reference into `w`. A store into another
  element through the same reference leaves it valid. Two arguments of
  one call, one passed `mut`, clash when one is reached through such a
  reference and the other may be the same place by origin.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/1404)
  on 2026-12-15 (#1404), option 1, provisional.
- Decision and rationale: the signature `-> ref [w] T` says only that the
  result lies in `w`. Without the callee's body, which a caller does not
  read, any part of `w` may hold what the reference points to. The
  ruling accepts that this also rejects safe programs, such as a change
  of a sibling field, which the compiler accepts.
- Upstream report: [draft](compiler-bugs/d0034.json) awaiting the human.

## A change of the list that holds the element

The bug record's reproducer:

```mojo
def f(ref a: W) -> ref [a] List[Int]:
    return a.x

def main():
    var w = W([1], [2])
    ref r = f(w)[0]
    w.x = [5]
    print(r)
```

The compiler prints freed memory: a different number on each run at the
default level, and `5` with `-O0`. The model rejects the use of `r`
(`invalidatedReference`). The suite program
`ownership/returned_part_change_holder` prints `r == 1` instead, which the
compiler prints as `False` on every run and at both levels. `ownership/returned_part_change_through_part`
is the mirror case: the change goes through the returned part, `l.xs`,
and the element is reached by name, `w.a.xs[0]`. The compiler prints `0`
by default and a large number with `-O0`.

## Safe programs that the ruling rejects

- `ownership/returned_part_change_sibling`: `w.b.append(4)` before the
  use of `r`, which prints `1`.
- `ownership/returned_part_change_through_part_other`: a change through
  `l.xs` before the use of `w.b.xs[0]`.
- `ownership/returned_part_mut_other_list`: `two(l.xs, w.b.xs)`, two
  different lists passed `mut`.
- `ownership/returned_part_change_int_field`: `w.k = 5`, where `k` is an
  `Int`, before the use of `r`, which prints `1`.

`ownership/returned_part_store_sibling_element` agrees with the compiler:
`w.b[0] = 7` stores into an element and frees no list, so `r` stays
valid. The rule compares shapes, which carry no types, so the change of
any field, even of an `Int`, may be a change of the part that holds the
list, and it invalidates `r`.

## Arguments that may be the same place

`ownership/returned_part_mut_same_list` passes the same list twice `mut`,
`two(l.xs, w.a.xs)`, where `l = f(w)` is `w.a`. The compiler accepts it,
and the length printed is `2` by default and `3` with `-O0`. In
`ownership/by_origin_mut_read_same`, `setw(s.wv().b, s.v.b)` passes one
value `mut` and `read`. `by_origin_mut_read_other` and
`by_origin_mut_read_sibling` pass `s.a` and `s.v.z` beside it. The model
rejects all of them (`argumentExclusivity`).
`ownership/returned_part_mut_array_element` is the same with an array:
`f` returns the element `w.arr[0]` of an array, and
`two(l[0], w.arr[0][0])` passes one value twice. The compiler prints `2`
by default and `3` with `-O0`, and the model rejects it. A returned part
may be a path of fields and elements of arrays, as an element of an
array is in place. The model also rejects
`ownership/returned_part_mut_sibling` and the case
`int_element_index_c1_0066`, `sd(gd)[0].w += gd.d.w`, where both
operands are the same value.

## Elements written after their list grows

The cases `int_element_index_c1_0057` to `0060` of
`order/int_element_index_1` write an element, `sl(gl)[i][i] += app(gl.xs)`,
where `sl` returns `gl` and its subscript returns `gl.xs`. `app` appends
to `gl.xs` before the element is written. By name, the element is not in
`gl.xs`, and the compiler accepts. The model rejects the write
(`invalidatedReference`).

## The compiler's own rule

When the reference is the whole of what the call returns, the compiler
already compares by origin: after `ref l = f(w)`, `two(l, w.x)` and
`two(l, w.b)` are both rejected. The model gives the same result. The ruling extends that
rule to every path below the reference.
