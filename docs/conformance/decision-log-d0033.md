# D-0033 in detail: a part of a returned reference taken by name

[The D-0033 ruling](decision-log.md#d-0033-a-part-of-a-returned-reference-taken-by-name-provisional)
makes a part of a reference that a call returns lie anywhere in the
reference's origin, as the call's signature says, and not in the part of
the same name.

## Summary

- Date: 2026-12-17
- Mojo release and commit: nightly 1.4.0.dev2026121305 (`bc7fccf2`)
- Programs: `tests/conformance/order/by_origin_*`, and the families
  `order/ref_part_*` and `order/bind_part_copy_literal`, which
  `known.json` lists under D-0033, with
  `ownership/returned_part_build_sibling`.
- Compiler: takes `self.wv().b`, where `wv(ref self) -> ref [self] V`
  returns `self.v`, to be `self.b`. It keeps `self.b` alive until the
  reference's last use, destroys the rest of `self` earlier, reads
  `self.b` in that position, and builds a new value in place in any other
  part of `self`. When `self` has a field `b`, it destroys `self.v.b`
  before the reference reads it.
- Model: a part of a reference that a call returns is the whole origin,
  `self` here. All of `self` stays alive until the reference's last use,
  all of it is read where the part is read, and building a value in
  place in it from such a part is rejected (`argumentExclusivity`), as
  building from the whole reference is.
- Classification: compiler bug, [ruled by the human](https://github.com/pmatos/mojo-grimoire/issues/1589)
  on 2026-12-17 (#1589), provisional.
- Decision and rationale: the signature `-> ref [self] V` says only that
  the result lies somewhere in `self`, so a fixed compiler keeps and
  reads all of it, and does not build a value in place in it while such
  a part is read. The compiler already does so for the whole reference
  (see [where the origin has no part of that name](#where-the-origin-has-no-part-of-that-name)),
  and the model orders the destruction of the fields as it does there.
- Upstream report: [draft](compiler-bugs/d0033.json) awaiting the human.

## A destroyed value read through the reference

`order/by_origin_ref_keeps_all`:

```mojo
struct S(Movable):
    var a: W   # W prints "del" and its id when destroyed
    var b: W
    var v: V   # V holds one field b: W

    def wv(ref self) -> ref [self] V:
        return self.v

    def go(deinit self):
        ref r = self.wv()
        print("a", self.a.id)
        print("r", r.b.id)
```

| | Output of `S()^.go()` with `a`, `b` and `v.b` holding 1, 2 and 10 |
| --- | --- |
| Compiler, default and `-O0` | `del 10`, `a 1`, `del 1`, `r 10`, `del 2` |
| Model | `a 1`, `r 10`, `del 1`, `del 2`, `del 10` |

The compiler destroys `self.v.b` first and then prints it through `r`.
`ref r = self.wv().b` with `print("r", r.id)` gives the same outputs
(`order/by_origin_ref_part_keeps_all`).

## A value built in place in what the reference may point into

`order/by_origin_element_built_from_part`, where `S` holds `ws: List[W]`,
`z: W` and `v: V`, `inner` returns `ref [self] V`, and `mk` prints the
id of its argument and returns a new `W`:

```mojo
def main():
    var s = S()
    s.ws[0] = mk(s.inner().z)
    print("end", s.ws[0].id)
```

The compiler destroys the old `s.ws[0]` first, then runs `mk`: `del 1`,
`mk 10`. By name, `s.inner().z` is `s.z`, apart from `s.ws`. The
reference may point into `s.ws`, so `mk` may read the element that the
store destroys. The model rejects the program (`argumentExclusivity`),
as the compiler rejects `s.ws[0] = mk(s.wz())`, where `wz` returns
`ref [self] W`. The compiler builds in place in the same way when `S`
has no field `z` (`order/by_origin_element_name_missing`), and the model
rejects that program too. `ownership/returned_part_build_sibling` is the
same case through a reference bound with `ref`.
`order/by_origin_copy_into_field`, an explicit copy into a field,
`s.c = s.wv().ws[0].copy()`, builds nothing in place. It departs in the
order in which the old `s.c` and the unused `s.b` die: the compiler
prints `del 2`, `del 1`, and the model `del 1`, `del 2`, as the read of
the part keeps all of `s` alive until the copy.

## The order in which the fields die

In a `deinit self` method, `print(self.wv().b.id, self.c.id)` reads all
of `self`, then `self.c` again. With `a`, `b`, `c` and `v.b` holding 1,
2, 3 and 10, the compiler prints `del 1`, `del 10`, `10 3`, `del 2`,
`del 3`, and the model `10 3`, `del 1`, `del 2`, `del 3`, `del 10`
(`order/by_origin_deinit_read_first`). With the operands swapped
(`order/by_origin_deinit_read_second`), the compiler prints `del 1`,
`del 10`, `3 10`, `del 3`, `del 2`, and the model `3 10`, `del 3`,
`del 1`, `del 2`, `del 10`.

## Where the origin has no part of that name

When `S` has no field `b`, the compiler cannot take `self.wv().b` by
name. For a read, it then takes the whole of `self`, keeps every field
alive to the read, and orders their destruction as the model does:

| Program | Compiler and model |
| --- | --- |
| `order/by_origin_ref_name_missing` | `a 1`, `r 10`, `del 1`, `del 10` |
| `order/by_origin_deinit_name_missing_second`: `print(self.c.id, self.wv().b.id)` | `3 10`, `del 3`, `del 1`, `del 10` |
| `order/by_origin_deinit_name_missing_first`: `print(self.wv().b.id, self.c.id)` | `10 3`, `del 1`, `del 3`, `del 10` |

For a value built in place from such a part, or copied from it, the
compiler does not do what it does for the whole reference, even with no
part of that name. The model rejects what the compiler rejects for the
whole reference, which is the rule by origin that the ruling asks for.
Where the compiler builds in place through the whole reference and then
reads freed memory, as in `s.ws[0] = mk(s.wws()[0])`, the model reads
first, as the compiler does for `s.ws[0] = mk(s.ws[0])`:

- `order/by_origin_element_name_missing`, `s.ws[0] = mk(s.inner().z)`
  where `S` has no field `z`: the compiler builds in place; it rejects
  `s.ws[0] = mk(s.wz())`, and so does the model on both.
- `order/by_origin_copy_into_field`, `s.c = s.wv().ws[0].copy()` where
  `S` has no field `ws`: the compiler prints `del 2`, `del 1`; with the
  whole reference, `s.c = s.wq().copy()` where `wq` returns
  `ref [self] W`, it prints `del 1`, `del 2`, as the model does on both.
- Nine cases of the `order/ref_part_*` families name only parts that `S`
  lacks: `ref_part_deinit_05`, `08`, `11`, `24` and `ref_part_plain_06`,
  `10`, `14`, `19`, `24`.

## A store through a part

`order/by_origin_store_through_part` binds `ref q = s.wv().b` and
assigns `q = s.v.b.copy()`, where `S` has its own field `b`. The compiler
destroys `s.v.b` and then copies from it, which prints nothing that
shows it. It does the same through the whole reference, `ref q = s.wb()`,
so this is no effect of the rule by name. Before this entry the model took `q` to be `s.b`, destroyed the
old value before the copy and stopped reading it. It now copies first
and agrees with the compiler's output.

## The suite programs

The families `order/ref_part_plain`, `ref_part_kn`, `ref_part_kzn`,
`ref_part_nok`, `ref_part_deinit` and `ref_part_c4`, and
`order/bind_part_copy_literal`, were written for the by-name rule (#1572).
108 of their programs depart under D-0033: in each, a field is ordered
against a part of a reference that a call returned, or a value is built
or copied in place from one, which the model rejects. The compiler
rejects each of those builds and copies when the call returns the part
itself, as `s.ws[0] = s.wb().copy()`. The rule decides nothing
else, so a program with no such part keeps its result.
