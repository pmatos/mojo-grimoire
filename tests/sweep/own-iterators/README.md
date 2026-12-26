# Feature: loops over a program's own iterators

A part of the feature of #2047
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`for x in r` and `[f(x) for x in r]` when `r` is a struct of the program.
[iterators](../iterators/README.md) (#1825) has `enumerate`, `zip` and the
other functions, [loop-else](../loop-else/README.md) has `else`,
[comprehensions](../comprehensions/README.md) has comprehensions.

## Rule

This rule explains the recorded result of every probe in this folder (steps
1 to 3 of the loop). The first hypothesis was the loop written out by hand,
and it held (`it_manual`, `it_manual_ok`).

1. **The loop.** `for x in r: body` is

   ```mojo
   var it = r.__iter__()
   while True:
       try:
           x = it.__next__()
       except:
           break
       body
   ```

   where `else` runs before that `break`, and `it` has no name. Everything
   else follows from the rules of calls, loops and deaths:
   - `r` is evaluated once and `__iter__` called once, by the convention of
     its `self`: read, `mut`, `var` or `ref`. `mut self` needs a place that
     can change (`it_mut_iter`, `it_mut_iter_temp`), `var self` copies a
     place and takes `r^` or a temporary (`it_var_iter`,
     `it_var_iter_place`).
   - With one `__iter__` that borrows and one that owns, a place takes the
     first, and `r^` or a temporary the second (`it_two_iters`).
   - A temporary `r` dies right after `__iter__`, unless the iterator holds a
     reference to it: then it lives as long as the iterator or the last
     element does (`it_owner_fix`, `rf_owner_deaths`). A variable `r` dies
     there too when it is not used later.
   - The body may change `r` when the iterator does not refer to it
     (`it_change_body`, `it_reassign_iterable`). An iterator that does sees
     the change (`rf_change_body`).
   - The iterator dies when no more elements are asked for: at the end of the
     loop, or on the way out by `break`, `return` or an error, before the
     rest of the body runs (`it_owner_break`, `it_owner_return`,
     `it_raise_body`).
   - Nothing is moved: an iterator with a move initializer that prints shows
     none (`it_owner_fix`).
2. **What is needed.** Only the two methods. No trait has to be declared
   (`it_basic`, `it_iterable_unconforming`), and `Iterable` and `Iterator` are needed only by functions,
   such as `enumerate`, `next(it)` and `List(r)` (`it_conf`, `it_next_fn`,
   `it_list_of`). `reversed(r)` does not use a `__reversed__`
   (`it_reversed`).
   - It is so in a generic struct or function too, and for an iterable that
     is a field or an element (`it_generic`, `it_generic_ok`, `it_generic_struct`,
     `it_field_iter`, `it_nested`).
   - A type that declares `Iterable` or `Iterator` must have the member
     `IteratorType` or `Element`, and the method, also when no loop uses it
     (`it_req_*`, `it_iterable_unconforming`, `it_member_same`).
   - `r` must have an `__iter__`. A type with only `__next__`, or with
     `__getitem__` and `__len__`, is `missingMethod` (`it_next_only`,
     `it_getitem_only`, `it_iterator_direct`,
     `it_iterator_direct_tmp`). A struct can be its own
     iterator (`it_self`, `it_next_self`).
   - Both take no argument but `self`; one with a default is fine
     (`it_default_iter`, `it_iter_takes_arg`, `it_next_takes_arg`), as are
     other versions beside it (`it_iter_overload_arg`, `it_next_overload`).
     Neither may be static (`it_static_iter`, `it_next_static`).
   - When `__iter__` returns a reference, the loop works on a copy of what it
     refers to (`it_iter_ref`, `it_iter_ref_copy`).
   - `__iter__` may raise, and the loop then raises (`it_iter_raises`,
     `it_iter_raises_noh`).
3. **The end.** `__next__` ends the loop by raising `StopIteration`. A
   `__next__` that does not raise at all gives a loop without end
   (`it_noraise`, `it_raises_never_noconf`), and one that returns nothing gives
   `None` (`it_next_none`). `__has_next__` and `__len__` are not looked at
   (`it_hasnext`, `it_len`). A `StopIteration` that the body raises is an
   error like any other (`it_stop_in_body`).
4. **The element.** `x` holds what `__next__` returns.
   - A value belongs to the loop, and dies at its last use in the step, or
     before the body when nothing uses it (`it_elem_T`, `it_dead`). `x` is read-only,
     `var x` and `ref x` can change it (`it_elem_mutate`, `it_elem_T_ref`),
     and only `var x` can be given away (`it_elem_M`, `it_var_move`). When it is moved to
     its name is in [iterators](../iterators/README.md), point 3
     (`it_elem_moves`).
   - A reference is bound as for a list: `x` reads it, `ref x` can change
     what it refers to if the iterator's origin can change, `var x` copies
     (`rf_ptr`, `rf_ptr_ref_self`, `rf_ro_mut`, `rf_plain_mut`). A temporary `r` cannot
     change (`ri_tmp_ref`), and `x` is a name of its own beside a variable `x`
     outside (`ri_target`).
   - A tuple can be taken apart, `for a, b in r` (`it_tuple_elem`,
     `it_pack`). Comprehensions are the same loops (`it_compr`).
5. **Which error.** The iterable is checked before the body
   (`it_order_err`, `it_order_err2`). A struct without `__iter__` is `missingMethod`
   (`it_noiter`). One whose `__iter__` gives something without `__next__`, such as a number, a
   list, `None` or itself, is `missingMethod` too (`it_nonext`, `nn_*`). An error in
   the iterable itself is the first (`nn_6`).
6. **`List(r)`** needs `Iterable` (`li_6`, `li_7`, `ld_15`) and asks `r` for **two** iterators:
   - It drops the first before it asks for the second (`ld_1`). It wants to know from the
     first how many elements to expect, and calls its `bounds` when the program wrote one (`ld_3`).
   - The second gives the elements until it raises. `r` is evaluated once, and
     dies after the second iterator, also when it is a variable that is not used later or `r^`
     (`ld_6`, `ld_16`, `ld_17`), and at the end of the statement's use of it when it is part of a
     value without a name (`ld_8`, `le_11`).
   - An element that `__next__` returns moves three times, twice on its way and once into the
     list, and once more each time the list grows (`le_1`, `le_3`). It is never copied (`le_2`),
     and still its type must be `Copyable` (`ld_4`). One that `__next__` returns a reference to is copied
     (`le_6`, `le_7`).
   - The type of the list is that of the elements, `List[T](r)` allows no other
     (`li_4`, `li_5`), and two iterables are `noMatchingInit` (`le_10`).
   - An iterator may refer to `r`, whose `IteratorType` then passes its origin on,
     with other parameters or without (`le_5`, `lm_1`, `lm_2`, `lm_4`).
7. **`Iterator` is a promise about errors.** A struct that declares it has a `__next__` that raises
   `StopIteration` or nothing. `raises`, `raises Error` and any other type are
   `traitConformance` (`lc_1` to `lc_4`, `ld_20`).

## How it was tested

220 random programs with one to three nested loops, `break`, `continue`,
`return`, errors, `else`, elements that print when they are made, copied and
destroyed, and iterables that are variables and temporaries, each ran beside
the same program with the loops written out as in point 1. All 220 pairs
printed the same. 30 are `random_*`.

## Not recorded

- A `__next__` that raises another error than `StopIteration`, in a type that
  does not declare `Iterator`. The compiler ends the loop and drops the
  error, which others have reported to Modular (`modular/modular#6841`). It
  also destroys an error in **every** step, one that was never made, so a
  plain `raises` crashes:
  [issue-2047-loop-error.json](../../../docs/conformance/compiler-bugs/issue-2047-loop-error.json).

## In the model

The model agrees with 188 of the 191 probes and [behind.json](behind.json)
lists the other 3: a loop in a function whose type parameter is `Iterable`
(`it_generic`, `it_generic_ok`, #1825), and an iterator with a type parameter
whose initializer takes `ref [Self.o] r` (`lm_3`, #1822; with a pointer
instead, `lm_4`, it agrees).
