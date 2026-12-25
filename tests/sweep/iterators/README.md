# Feature: enumerate, zip, reversed, map, filter and iterators

A feature of the rule loop (#1825)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
the functions that make one loop out of others. It combines with settled
rules: copies and moves ([transfers](../transfers/README.md), #1594),
deaths ([destruction](../destruction/README.md), #1592), what a `for` loop
binds ([iterable](../iterable/)) and tuples
([tuples](../tuples/README.md), #1332). Loops over `Dict` and `Set` are in
[dict](../dict/README.md).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The first hypothesis was that
`enumerate(xs)` binds a reference to each element, as `for x in xs` does.
It does not: **an element of a borrowed list is copied into the tuple**,
and then moved a fixed number of times.

1. **The functions.** All are in the prelude, and take what a `for` loop
   takes: a list, an array, a range, a `Dict`, a `Set`, a slice, an
   `Optional`, another of these functions, or a type with an iterator of
   its own (`en_array`, `en_range`, `en_dict`, `en_set`, `en_span`,
   `en_opt`, `en_nested`, `en_userit`). `product` must be imported from
   `std.itertools` (`pr`).
   - `enumerate(it)` gives tuples of a count and an element. The count
     starts at 0 or at `start=n`, an `Int` given by keyword only
     (`en_start`, `en_startneg`, `en_startpos`, `en_starttype2`).
   - `zip(a, …)` takes one iterable or more and ends with the shortest
     (`zp`, `zp_one`, `zp_five`). `zip()` is `ambiguousCall` (`zp_zero`).
     There is no `strict` (`zp_strict`).
   - `map(it, f)` and `filter(it, f)` take the iterable **first**
     (`mp`, `mp_rev`, `fl_lambda`). `f` takes one parameter, may not raise,
     and `filter`'s gives a `Bool` (`mp_two`, `mp_raises`, `fl_int`). They
     are lazy (`mp_unused`).
   - `reversed(it)` takes a list, an array, a range, a `Dict`, its
     `items()` and `values()`, and a `Set` (`rv`, `rv_array`, `rv_range`,
     `rv_dict`, `rv_set`). A `String`, a tuple and the result of another
     of these functions are `noMatchingInit` (`rv_str`, `rv_tuple`,
     `rv_enum2`, `rv_zip`, `rv_rv`), a list literal is `ambiguousCall`
     (`rv_lit`).
   - `reversed` of a range walks the numbers of the range from its last one,
     whatever its step (`rr_neg`, `rr_i8c`), also next to the bounds of its
     type (`rr_ov`, `rr_ov2`). An empty range stays empty (`rr_empt`,
     `rr_zero`). A range of `Float64` works too, with the values that its
     elements have by position (`rr_f`). The result is a range of a type of
     its own (`rr_ty`, `rr_ty2`) with a length (`rr_len`).
   - Other arguments that do not fit are `noMatchingInit` (`en_int`,
     `en_none`, `en_noitertype`, `en_kwbad`). The parameters are `iterable`
     and, of `reversed`, `value` (`en_kwiter`, `rv_kw_2`).
   - The results have no length, no subscript and cannot be printed
     (`en_len`, `en_idx`, `en_bare`). `List(…)` of one makes a list
     (`en_list`, `rv_list`, `ls_range`).
2. **When it runs.** The arguments are evaluated once, before the loop
   (`en_order`, `zp_order`). Each step of the loop asks the outer iterator
   for one element, which asks the inner ones. `zip` asks each iterable in
   order. When one has ended, what this step took from those before it dies,
   and the loop ends (`zp_first_short`, `zp_three_T`).
3. **What a step costs.** The step is a sum over the nesting. Only types
   with a move initializer that prints show it (`mt_*`, `zm*`).

   | Iterator | To give one element, it |
   | --- | --- |
   | a borrowed list, inside another function | copies the element |
   | an owned list, `xs^` or a temporary | moves it out |
   | `reversed(xs)` | as a borrowed list |
   | `enumerate(it)` | takes one from `it`, then moves it twice |
   | `zip(a, …)` | takes one from each in turn and moves each three times at once, then moves each once more, in order |
   | `map(it, f)` | takes one from `it`, moves it once, calls `f`, and destroys it if `f` only read it |
   | `filter(it, f)` | takes one, moves it once, calls `f`; if `True` moves it once more, else destroys it and takes the next |

   Then the loop binds it:
   - one name, `p` or `var p`: no move when a statement of the body reads
     the name itself, even only a part of it (`nm_e_p1`, `nm_eo_ref`,
     `en_MVp`, `lv_use`). A read inside a block that the body holds, in the
     condition of a `while`, in an arm of a conditional expression or in the
     right operand of `and` or `or` does not count, whether it runs or not
     (`lv_if`, `lv_loop`, `lv_whilec`, `lv_tern`, `lv_and`, `lw_try`). The
     iterable of a `for`, the condition of an `if`, and a statement after one
     that may leave the body do (`lw_inner`, `lv_ifret`, `lw_contT`). Without
     such a read every part is moved once more, and the tuple dies
     before the body when nothing uses it at all (`mt_en_p`, `mt_en_vp`).
     This holds for any loop that owns its elements, such as `for p in xs^`
     (`mt_L_o_p`, `zmforx`);
   - a pattern, `i, x`: no move. The names are references into the tuple,
     which lives in a hidden temporary;
   - `var i, x`: as `var i, x = e` ([tuples](../tuples/README.md), rule 6):
     every part is moved once, then a part whose name no statement reads
     itself once more, and one that nothing uses dies there (`lt_pat`,
     `lt_pat2`, `lt_pat3`).

   A tuple inside a tuple moves part by part, first to last. So
   `for i, x in enumerate(xs)` copies each element and moves the copy
   twice, and `for i, x in enumerate(zip(a, b))` moves each copy six times.
   `List(it)` moves each element three times more (`zmlist`).
   - An element type that only moves works over `xs^` (`en_ownedM`). Over a
     borrowed list the compiler cannot build the function, an error with no
     class (see below).
4. **What the names are.**
   - `i, x` are read-only: `x += 5` and `x^` are `immutablePlace` and
     `transferFromElement` (`en_mutx`, `en_reassign_i`, `en_xferx`), and
     `i, ref x` is `immutablePlace` (`en_Tref`). Changing the list in the body does not change `x`, a copy
     (`en_mutloop`, `en_mutloopT`).
   - `var i, x` owns both and can change or give them away (`en_Tvar2`,
     `en_takevx`, `en_Mxt`). `i, var x` copies `x` out of the tuple again
     (`en_Tvar`, `en_takevx2`).
   - `p` alone is the tuple, `p[0]` and `p[1]` its parts (`en_pair`).
   - A pattern of another size is `invalidType` (`en_three`, `zp_unp3`,
     `en_unp_flat`); a nested one is `i, (x, y)` (`en_unp_nest`).
   - The tuple dies at its last use in the step (`en_T`, `en_MV`).
   - `reversed(xs)` alone gives references, as `for x in xs` does: no
     copies, and `for ref x in reversed(xs)` changes the list (`rv_T`,
     `rv_ref`). A list of a type that only moves is still `noMatchingInit`
     (`rv_M`).
5. **Borrowed and owned.** Each function has a version that reads its
   iterables and one that owns them. An overload is chosen by cost, here as
   for any function of the program (`ufMV*`, `ufT*`;
   [variadic-overloads](../variadic-overloads/README.md) has the general
   rule):

   - passing a **place** to a `var` parameter costs 2,
   - passing an **owned value** to a parameter that reads costs 1,
   - the lower sum wins, and equal sums are `ambiguousCall`.

   So with `k` of `n` lists written with `^`, `zip` reads all of them when
   `k < 2 * (n - k)`, and even the owned ones are copied (`zx_bo`,
   `zx_bbo`, `zx_bboo`, `zy53_B`). With equal sums, 2 of 3 or 4 of 6, it is
   `ambiguousCall` (`zx_boo`, `zy64_amb`). Otherwise the version that owns
   is chosen, and a list written without `^` is `implicitCopy` (`zx_booo`,
   `zy54_O`), unless none is (`zx_oo`).
   - A range has only the version that reads, so a `zip` with a range
     copies (`zx_o_rng_o`, `zx_rng_o`).
   - The result of a function over an owned list has only the version that
     owns: `zip(a, enumerate(b^))` is `implicitCopy` (`zx_b_eno`).
     `enumerate(b)` has both (`zx_b_en`, `zx_o_en`).
6. **References.** An iterator holds a reference to what it walks.
   `enumerate(xs)`, `reversed(xs)` and a slice `xs[a:b]` can change `xs` by
   it if `xs` can change; `zip(xs, …)`, `map(xs, f)` and `filter(xs, f)`
   only read `xs`. An iterator made of another one holds what that one
   holds. Two arguments of one `zip` that refer to the same place are
   `argumentExclusivity` when one of them can change it: `zip(xs,
   enumerate(xs))` (`hz_x0`), `zip(reversed(xs), reversed(xs))` (`hz_x4`),
   `zip(xs, map(reversed(xs), f))` (`hz_y5`), `zip(xs, xs[1:])`
   (`zp_slice`).
   - `zip(xs, xs)`, `zip(map(xs, f), xs)` and `zip(enumerate(zip(xs, ys)),
     xs)` only read it and are fine (`zp_same`, `hz_x6`, `hz_y1`), and so is
     any call on a list that a function only reads (`zp_ro_slice`, `hz_ro`)
     or on a copy (`hz_x20`).
   - Two elements of one list count as the same place, whatever their
     indices (`hz_x13`), and two fields do not (`hz_x15`).
7. **`iter` and `next`.** `var it = iter(xs)` makes an iterator.
   `next(it)` gives a **copy** of the next element of a borrowed list, so
   changing what it gives leaves the list alone (`it_next`, `nx_T`,
   `nx_ref`, `nx_Tref`); this is why the functions of point 3 copy.
   `it.__next__()` gives the reference that a `for` loop binds (`nx_meth`).
   At the end `next` raises `StopIteration`, so it needs a handler
   (`it_stop`, `nx_type`, `nx_noraise`). `for x in it` walks a copy of the
   iterator, which can be walked again (`it_for`, `nx_forcopy`,
   `en_value`).

## Predictions

- 68 of 68 programs with random nestings of these functions over lists of
  0 to 3 elements, borrowed or owned, were predicted line by line. 28 are
  recorded, `i2_*` and `i3_*`. The programs that found point 5 are not
  counted.
- Point 5 was found on `zip` of up to 4 lists, and then predicted 31 of 31
  other cases: `zip` of 5 and 6, and functions of the program.

## Not recorded

- `enumerate`, `zip`, `map` and `filter` over an **owned array**, such as
  the literal in `enumerate([a^, b^])`, destroy the elements too early, and
  the loop reads freed memory. This is a likely compiler bug,
  [issue-1825.json](../../../docs/conformance/compiler-bugs/issue-1825.json).
  Arrays of `Int` give the right result (`en_lit`, `zp_lit`).
- Errors that have no class yet:

  | Program | The compiler's first error |
  | --- | --- |
  | `reversed` of a range of an unsigned type, or of a range that is reversed | `function instantiation failed` |
  | `for i, x in enumerate(xs)` and `next(iter(xs))` with a borrowed list of a type that only moves | `function instantiation failed` |

## In the model

`Parse/IteratorCalls` chooses the version (rule 5) and `Parse/Iterators`
gives the steps of a loop (rules 2 to 4). Not modelled yet:

- an iterator of others as a value: `var it = enumerate(xs)`, `List(it)`,
  `iter(xs)` and `next(it)` of a list, `reversed` of a range outside a loop;
- `filter` inside `zip` after another iterable (`i2_5`);
- patterns that mix `var` or `ref` with plain names, `i, var x`;
- a `lambda` as the function of `map` and `filter` (#937);
- loops over a `Dict`, a `Set`, an `Optional` or a type with an iterator of
  its own inside these functions. The functions of `std.itertools` have a
  folder of their own, [itertools](../itertools/README.md);
- `reversed` of a slice or a view (`rv_slice`, `rv_view`);
- `enumerate` of a list or of its `reversed`, which ends the references into
  the list and its views, as a change of the list does (`en_ends_*`); that of
  a slice, a view or a `zip` does not (`en_keeps_*`, `en_view_ends_view`);
- `zip(p, p)` and `zip(p, p[1:])` of a parameter `p: Span`, which are
  `argumentExclusivity` (`zp_view*`);
- a slice as an owned argument in the costs of point 5: `zip(xs, a[0:], b[0:])`
  is `ambiguousCall`, as with two list literals (`zp_two_slices*`);
- the names of parameters other than `start` (#1740);
- the moves that an owned array costs, and a list that dies before the body
  of a loop over it that names nothing (`mt_L_p`, `mt_rv_p`).
