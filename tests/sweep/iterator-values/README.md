# Feature: iterators as values

Part of the feature "iterators" of the rule loop (#1825)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): an
iterator of the library that a variable holds, that another function takes or
that a call returns, and `next`, `List`, `any`, `bounds`, `count` and `nth` of it.
What a loop does with an iterator that its own head makes is in
[iterators](../iterators/README.md) and [itertools](../itertools/README.md), and
an iterator over a text in [text-iterators](../text-iterators/README.md).

The programs print `copy`, `move` and `del` with the number of a value, and a
copy has 100 more than its original.

## Rule

1. **What makes one.** `iter(x)`, `reversed(x)`, `enumerate`, `zip`, `map`,
   `filter`, the functions of `std.itertools`, and `keys()`, `values()` and
   `items()` of a dictionary give a value of a type of its own.
   - Its type names the types of the iterators it is made from, and where the
     values that it reads are. So a variable takes an iterator over the same list
     again (`w_assign`), but not one over another list (`w_assignother`).
   - `iter(x)` takes a list, an array, a view, a range, a dictionary, a set, a
     deque, an `Optional` or an iterator, which stands for itself (`x_iterit`,
     `x_iteriter`). A `String` is `noMatchingInit` (`x_iterstr`).
   - It has no length, no order, no equality and no `in`, is no condition
     and cannot be printed (`w_len`, `w_leniter2`, `x_max`, `x_eq`, `x_in`, `x_bool`, `x_print`).
2. **What it holds.** Over a place it holds a pointer to it, and over a value,
   `xs^` or the result of a call, the elements themselves.
   - One that points sees a change of an element (`w_changeenum`, `u_change`), but not one
     of the length, which it took when it was made: `append` gives it no more to
     walk (`x_grow`, `w_changezip`).
   - `cycle` of a value, and `keys()`, `values()` and `items()` of one, point to it, and it lives on
     without a name until the iterator's last use (`t_cyc2`, `s_dicttemp`).
     `cycle` of an iterator that owns elements is `noMatchingInit` (`r_cyctake`),
     and `cycle` of a value whose elements cannot be copied is rejected where it is compiled (`s_iocyc`).
   - What is left in an iterator that owns elements dies with it (`y_leftown`, `y_leftiter`, `y_leftrev`).
3. **Copies.** An iterator over a list, an array or a view, and a range, copies by its
   name alone (`x_itercopy`, `s_rcopy`). One that is made of others copies by `copy()`
   only (`w_copyit`, `x_enumcopy`), and one that owns elements not at all
   (`x_iterown_copy`, `w_enumowncopy`).
   - A `for` over the name of an iterator walks a copy, so the iterator is where it
     was after the loop (`w_loop`, `w_enum`, `w_nested`). Over `it^` it walks the
     iterator itself (`w_loopown`, `w_enumown`).
   - A function that makes an iterator takes a copy of one that it is given by
     name (`w_nested2`, `y_enumit`), and the iterator itself after `^` (`w_nestedgiven`, `y_enumitT`).
4. **`next(it)`** is `it.__next__()`, which raises `StopIteration` at the end
   (`w_zipshort`, `x_nonraise`, `y_unusedexc`), and gives a value of the caller's own.
   - Its argument must be an iterator that may change: `next(xs)` of a list is
     `typeMismatch` (`t_nxlist`, `t_nxint`, `t_nxstr`), and `next(iter(xs))` or `next(range(3))` is
     `immutablePlace` (`x_nexttemp`, `x_nexttemp2`, `t_nxrange`).
   - `it.__next__()` of an iterator over a list, an array, a view or a dictionary gives a
     reference to the element, through which it may change (`w_ref`, `t_nxref3`). `next(it)` copies the
     element and moves the copy once more (`w_next3`, `t_nxref`, `t_nxref2`).
   - Any other gives the element at the cost of the tables of
     [iterators](../iterators/README.md) and [itertools](../itertools/README.md), without the moves of the loop,
     and `next(it)` moves it once more (`w_enum`, `w_zip`, `w_filter`, `w_take`,
     `w_product`, `w_repeat`).
   - `drop` leaves out its elements at the first call, not when it is made (`w_drop`).
5. **`bounds()`** gives the least number of elements left and, if there is one, the most:
   `Tuple[Int, Optional[Int]]` (`x_bounds`, `z_bounds`, `b_1`).
   - `filter` may leave out all: 0 and the most of what it walks.
   - `take(it, n)` has at most `n`, `drop(it, n)` `n` fewer, and `zip` the least of all.
   - `take_while`, `drop_while`, `cycle`, `count` and `repeat` give 0 and no most.
6. **`List(it)`** and `List[T](it)` walk a copy, and first ask a copy of its own for
   `bounds()`, to make room for the least number (`w_list`, `z_lfilter`, `z_ltw`, `z_lint`). So an iterator that
   owns elements has no list (`z_literown`, `u_listown`), and `T` must be the type of the elements (`x_listT`).
   - `any(it)` and `all(it)` walk a copy and stop as soon as the answer is known (`x_any`, `z_any`, `z_anylist`).
   - `it.count()` and `it.nth(n)` take the iterator itself (`x_nth`, `x_count`, `z_nth`, `z_nth2`, `z_count`).
7. **An `Optional`** is walked as a list of one element or none. Its iterator copies the value, or takes that of `o^`,
   and does not see a later change (`r_optnext`, `r_optchange`, `t_optone`, `t_ownopt`, `r_optref`).
8. **`reversed` of a range** is a type of its own, whatever the range (`r_ty`, `r_ty2`, `s_rrange`), with `start`,
   `end` and `step`: the next value, the last one, and the distance, which is above 0 (`r_field`, `s_rzero`, `s_rstr2`).
   - It has `len` and elements by index, and copies by its name (`s_rseq2`, `s_rcopy`).
   - Like a range it is only read, so `zip(reversed(range(3)), f())` copies the elements of the list (`g_revzipmade`).
   - A range of floating-point numbers keeps its fields as they are given (`t_rf1`), and has no `bounds()` and no
     `List` (`g_flist`, `g_fbounds`).
   - `reversed` of it, or of a range of unsigned numbers without a step, is `violatedConstraint` (`g_revrevz`, `t_ru1`, `t_ru2`, `t_ru3`).
   - `reversed` takes a dictionary, its `values()` and its `items()` too (`s_dictrev`), but no other iterator.
9. **Two uses of one place.** An iterator is a reference to what it walks, with the rules of references: two that may
   change one list are no elements of one literal (`x_store`, `u_store`), and one that a list was moved from under is used no more
   (`x_movedlist`). A tuple and an `Optional` hold one (`x_tuple`, `x_opt`).
10. **The names of a loop.** `for ref p in enumerate(xs)` names the tuple of the round, which may change and leaves
    `xs` as it is (`u_ref1`, `u_ref2`, `u_ref5`). The names of a pattern after one `ref` do not change (`u_ref3`), and after
    `var` those that have a `var` do (`u_var1`, `u_var2`, `u_var3`).

11. **An iterator given to a function** (`gv_*`, `e_*`). The function first evaluates all its arguments. Then it takes the
    iterators among them one after the other: the version that reads copies each, and the one that owns moves each.
    - `enumerate`, `map`, `filter`, `take`, `cycle` and the like copy it and move the copy once, or move it twice. `zip` copies
      it and moves the copy twice, or moves it three times.
    - `product` takes all of them before it makes the first pair, from the last two to the first. Its copy of the second iterator
      ends, and the next copy is made, before it asks the first for an element.
    - So an iterator without a name that is only read dies after the call. `zip` is the exception: its type
      names the iterators that it copied, and they live as long as it.
    - `it^`, given to the version that reads, is only borrowed, as anywhere
      ([transfers](../transfers/README.md), rule 5). `it` may be used again.
12. **When the tuple of a round dies.** In `for i, var x in …` the variable `x` is copied out of the tuple. When both
    are used no more, the tuple dies first (`u_varT`, `d_2`, `d_5`).

## What is left

- **An `Optional` given to `zip`** (`gv_k7` to `gv_k10`, `gv_t8`): the function makes the iterator of an `Optional` itself, so
  its copy comes later than in the model.
- **When a value without a name dies**: a list in the head of a loop that never uses its element dies before the first round
  (`gv_w1`), and a `break` out of a loop over a `product` ends its values in another order (`gv_m7`).
- `gv_y2`: `(i, var x), var y` copies what the compiler moves.
- `b_1`: `bounds()` of a range.
- Functions with a parameter `I: Iterator` or `Iterable` (`x_param`, `x_paramiter`).
- Which of two errors is first: `y_mapval`, `r_ty4`, `gv_t6`.
- `b_optT` and `r_cycown2`: one move more, or an earlier death, of a value without a name.
