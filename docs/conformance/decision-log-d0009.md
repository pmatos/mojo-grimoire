# D-0009 in detail: an index of an `Int` other than 0 is ignored

This page holds the programs and the evidence of
[D-0009](decision-log.md#d-0009-an-index-of-an-int-other-than-0-is-ignored-provisional),
whose summary stays in the decision log, so that the log stays within the
file-size budget.

## Summary

The decision log held this summary of the entry until 2026-12-10,
when it came to keep one line for each entry and the fields moved here
(#853).

- Date: 2026-11-21
- Mojo release and commit: nightly 1.3.0.dev2026111905 (D-0007)
- Programs: `tests/conformance/basics/`, `int_index_*`, listed
  [below](#programs).
- Compiler: `Int`'s `__getitem__` and `__setitem__` check no index:
  `k[1]`, `k[-1]` and `k[three()]` read `k`, and `k[1] = 5` stores into it,
  with no error, also with `-O0` and `-D ASSERT=all`
  ([detail](#compiler)).
- Model: index 0 reads and writes the `Int`; another index is checked as
  an array's of length 1, at compile time or run time. Passed `mut` or
  `ref`, `k[i]` is a temporary, written back for `mut`
  (#222, [detail](#model)).
- Classification: compiler bug, ruled by the human on 2026-11-20 (#127),
  option A, provisional until discussed with Modular.
- Decision and rationale: the fixed compiler applies its own rule for
  arrays on the pin, by analogy, since neither the docs nor the compiler
  state one for `Int` ([evidence](#evidence)).
- Upstream report: [drafted](compiler-bugs/d0009.json), not filed.

## Programs

In `tests/conformance/basics/`, each listed in `known.json` under D-0009:

- `int_index_constant_out_of_bounds.mojo`: `print(k[1])` prints `7`; the
  model rejects it as `constantIndexOutOfBounds`;
- `int_index_negative.mojo`: `print(k[-1])` prints `7`; the model rejects it
  as `negativeIndex`;
- `int_index_store_out_of_bounds.mojo`: `k[1] = 5` then `print(k)` prints
  `5`; the model rejects it as `constantIndexOutOfBounds`;
- `int_index_computed_out_of_bounds.mojo`: `k[three()]`, with `three()`
  returning 3, prints `7`; the model prints the line before it, then fails
  at run time with `indexOutOfBounds`;
- `int_index_popped.mojo`: `k[xs.pop()]`, with `xs = [0, 2]`, prints `7`
  twice; the model fails at the first, which pops 2.
- `int_index_mut_reread.mojo`: `rm(n[i], i)`, with `rm` adding 1 to both,
  prints `6 1`. The index is read again to store the element back, after
  the call made it 1 (`int_index_mut_reread_getter` shows the second
  read through a getter); the model fails there with `indexOutOfBounds`.

In `tests/conformance/order/`, seven generated cases of
`int_element_index_1`, also listed under D-0009, store through an element
of an element: `int_element_index_c1_0023`, `_0024`, `_0035`, `_0045`,
`_0046`, `_0047` and `_0052`. In `k[J][I] += st(x, 1)`, the inner index `J`
is read after the value, as for a struct's getter, so it reads the 1 that
the call stored. These programs finish; the model fails at run time with
`indexOutOfBounds`.

The programs on which the model agrees are `basics/int_index.mojo`, index 0
read and written through a variable, a field, an element of a list, another
index and `+=`, `basics/int_index_store_order.mojo`, the index evaluated
before the value, and three in `rejected/`: `int_index_bool`
(`typeMismatch`), and `int_index_ref_binding` and `int_index_ref_return`
(`escapingReference`: "value of type 'Int' doesn't have a memory origin").
Passing the element to a `mut`, `ref` or operator method is recorded in
`basics/int_index_mut_inc`, `_one`, `_two`, `_two_elem`, `_setk`,
`_setk_swap`, `_three`, `_computed`, `_method`, `_transfer` and
`_invalidate`, `basics/int_index_ref_temp` and `basics/int_index_radd`.
Assigning through a reference bound to the element is rejected in
`basics/int_index_ref_assign_local` and `_assign_origin`, both
`immutablePlace`, as the compiler reports "expression must be mutable in
assignment" for both.

## Compiler

The nightlies 1.3.0.dev2026111905 and 1.4.0.dev2026121305 accept every
index of an `Int`, and act on its one element: `k[1]`, `k[-1]`, `k[1 - 2]`,
`k[9223372036854775807]` and `k[three()]` read `k`, and `k[1] = 5`,
`k[-1] = 5` and `k[three()] = 5` store into `k`. Building with `-O0` or with
`-D ASSERT=all` changes nothing on the first (probed 2026-11-20 and
2026-11-21), and neither does `-O0` on the second (2026-12-15).

At `10c54f6f5b`, `SIMD.__getitem__(self, idx: Int)` (`std/simd.mojo:1193`)
and `SIMD.__setitem__(mut self, idx: Int, val)` (`std/simd.mojo:1209`) lower
to `pop.simd.extractelement` and `pop.simd.insertelement`, with no bounds
check: every index probed acts on the one element.

## Model

The model types an index of an `Int` as an `Int`, the `Int` itself, as the
compiler does, and checks the index as an array's of length 1: a constant
index, made only of integer literals and operators, is rejected when it is
negative (`negativeIndex`) or at least 1 (`constantIndexOutOfBounds`), and a
computed one other than 0 fails at run time (`indexOutOfBounds`). Both
rejections are reported late, as for an array, so an unknown name in the
value assigned comes first, as in `x[0][1] = g()`. An unknown name after
the index in the same expression, as in `print(k[1], zz)`, still comes
second, as for an array, an order left to #96 and #142.

A store `k[i] = v` is `k.__setitem__(i, v)`, whose index the compiler reads
as an argument, once `v` is evaluated: with `i = 0` and `v` a call that
sets `i` to 2, the compiler stores into `k`, ignoring the index, and the
model fails at run time on the index 2, as the fixed compiler would check
the index it receives. The array of one element on the pin is no guide
here, since an array locates its element before the value. The human ruled
this late read on 2026-11-21 (#127). The evidence is the pin's own order of
evaluation for a wider vector: on a `SIMD[DType.int, 4]`, `v[i] = seti(i)`
writes lane 2, at the default level and at `-O0` alike.

As an operand of an operation, an argument passed by value or `ref`, an
argument of `print`, an operand of a binary operator other than `and` and
`or` or an element of a literal that does not stand, `k[i]` is read late
(#1582): its index runs its calls in its turn, but the getter reads the
places in the index and checks the index once every operand is
evaluated, in operand order among the subscripts read late. So the check
of a computed index sees what the later operands left: in
`show(k[i], bump(i))`, with `i = 0` and `bump` setting `i` to 1, the
model fails at run time on the index 1, as the fixed compiler would.

The element has no memory origin of its own: `ref r = k[0]` is
`escapingReference`, as the compiler reports. Passed `mut` or `ref`, the
model passes `k[0]` as the compiler does (#222). A `mut` parameter
receives a temporary that the call writes back when it returns, the last
such argument first, so `two(k[0], k)` and `two(k[0], k[0])` print `8`,
`setk(k[0], k)` prints `5` and `setk(k, k[0])` prints `100`; a `ref`
parameter receives an immutable temporary, so `ref r = same(k[0])` prints
`7` after `k = 9`. The temporary's index is still checked as above:
`inc(k[1])` is `constantIndexOutOfBounds`, `inc(k[-1])` is
`negativeIndex`, and `inc(k[three()])` fails at run time with
`indexOutOfBounds`, where the compiler acts on the element. The temporary
is the model's `tempBack` cell: the base is located and the index is
evaluated once when the argument is prepared, so the write-back stores
into the `Int` that was located whatever the index expression says later,
and a change of the base as a whole invalidates the temporary
(`wipe(xs, xs[0][0])` is `invalidatedReference`).

## Evidence

The array of one element on the pin, `var k = [7]`, gives the fixed
behaviour for every program above: `k[1]` and `k[1] = 5` are rejected with
"constraint failed: index is out of bounds", `k[-1]` and `k[1 - 2]` with
"constraint failed: negative indexing is not supported", and `k[three()]`,
`k[three()] = 5`, a computed `-1` and `k[xs.pop()]` fail at run time with
"index N is out of bounds, valid range is 0 to 0". `InlineArray` checks a
constant index with `comptime assert` and a computed one with
`check_bounds` (`std/collections/array.mojo`). A list gives the same
`negativeIndex` (`rejected/negative_index_expression`). Neither the docs nor
the compiler states a rule for an `Int`'s index, so the evidence is this
analogy, and the ruling is provisional.
