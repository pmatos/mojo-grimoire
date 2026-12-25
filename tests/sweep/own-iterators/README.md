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
   (`it_noiter`). One whose `__iter__` gives something without `__next__` has
   no class yet (below).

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
- Errors that have no class yet: `'R' does not conform to 'Iterable'`, for an
  iterator without `__next__` (`it_nonext`, `it_nonext_struct`).

## In the model

The model agrees with 91 of the 104 probes and [behind.json](behind.json)
lists the other 13:

- a `__next__` that returns a reference, and iterators whose fields hold a
  pointer (`rf_*`), which wait for pointers in fields (#1822);
- `enumerate`, `zip` and `List(r)` over a struct of the program (`it_conf`,
  `it_list_of`);
- a loop in a function whose type parameter is `Iterable` (`it_generic`,
  `it_generic_ok`);
- an `__iter__` that gives something without a `__next__`, which has no class
  yet (`it_nonext*`, `it_order_err2`).
