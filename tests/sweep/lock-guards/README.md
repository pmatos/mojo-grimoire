# Feature: locks, part 2: guards inside operations

The second folder of the feature of #2510. The rule of the five types is in
[locks](../locks/README.md), and its points 1 to 13 are meant here. This folder
holds the probes that a second reader wrote against that rule, and the parts of
the rule that they changed: when the guard of `m.lock()[]` lets go inside a
larger operation, and what may be done with two references into one mutex.

It combines locks with [operand order](../operand-order/README.md),
[destruction](../destruction/README.md), [origins](../origins/README.md),
[ternary](../ternary/README.md), [chains](../chains/README.md),
[with](../with/README.md), closures, `Dict`, `Optional`, literals, loops,
errors and threads. The templates are those of `../locks/`.

## Rule

Locks add nothing of their own to this. `lock()` is a call that gives a value,
`g[]` is a call that gives a reference, and the settled rules say the rest.

**A. When a guard with no name lets go.** `m.lock()[]` is a nested call, so the
[five steps](../operand-order/README.md) hold: all nested calls of an operation
run first, in the order of the text, and only then are their references read.

1. So the guard is held while every later operand is evaluated, whatever kind of
   parameter takes the value: read, `var` (`ex_var_arg`, `ex_var_arg_text`,
   `ex_struct_init_two`), or one that converts it (`ex_optional_arg`,
   `ow_guard_converted_argument`). If a later operand locks `m`, the program
   waits. An earlier one does no harm.
2. It then depends on how the parameter takes the value.
   - A type that is passed by value, such as `Int` or a
     `TrivialRegisterPassable` struct, is read before the call runs, so the
     guard is gone **inside the function** (`ex_int_param`,
     `ex_register_struct_param`, `ow_guard_int_argument`). The same holds of a
     copy for a `var` parameter and of a conversion (`ex_var_text_param`,
     `ex_optional_param`, `ex_method_receiver_copied`).
   - A value taken by reference, such as a `String`, a struct in memory, a
     generic `T` (also for an `Int`), a receiver, and each value of `print`, holds the
     guard until the call is done (`ex_text_param`, `ex_generic_param`,
     `ex_method_receiver`, `ex_own_operator`, `ex_writer_locks`).
3. The guard ends within a smaller operation when that operation gives a value
   of its own: `Int(x)`, `-x`, `not x`, arithmetic, a comparison, a call, an
   arm of a conditional (`ex_ternary_*`), either side of `and` or `or`, the
   first comparison of a chain, for a `String` too (`ex_chain_text`), the
   argument of `range` (`ex_range`), a test, a `match` (`ex_match`).
4. An index of a list or an array is evaluated to its value at once, so
   `xs[m.lock()[]] = bump(m)` works (`ex_index_store_bump`, `pa_index_late`). A
   key of a `Dict` is an argument, so `d[m.lock()[]] = bump(m)` waits, and so
   does `print(d[m.lock()[]], bump(m))` (`ex_dict_store_key`, `ex_dict_read`).
5. The elements of a literal are operands of what encloses it, so
   `[m.lock()[], bump(m)]` waits (`ex_set_literal`, `ex_dict_literal`,
   `pa_dict_literal_values`). An element that is converted is a nested call of
   its own: with the type `List[Optional[Int]]` or `Tuple[Optional[Int], Int]`
   the guard ends at that element (`ex_list_optional`, `ex_tuple_optional`,
   `ow_guard_typed_elements`).
6. `for x in m.lock()[]` holds the lock as long as an iteration can follow or `x` is
   used. A path that leaves the loop lets go where it no longer needs either, also inside
   the body (`ex_loop_break_in_body`, `ex_loop_leave_*`, `ex_loop_else`). A
   comprehension and `enumerate` do the same.
7. `with m.lock()[] as x` holds it until `__exit__` has run, while
   `with C(m.lock()[])` lets go when `C` is made (`ex_with_*`).
8. `Pointer(to=m.lock()[])` and `ref x = m.lock()[]` keep the guard until their
   last use (`ex_pointer_to_temporary*`, `ex_ref_*`).

A guard with a name follows the same steps: `print(Int(g[]), bump(m))` works,
since the last use of `g` is over, and `print(g[], bump(m))` waits
(`ex_named_*`).

**B. Two references into one mutex.** The origin of a guard is the whole mutex,
and it can be changed. So every call that takes the guard counts as a change of
the whole mutex. `g[]` is such a call, also when `g` is only read, and so is
`m.lock()`.

9. It invalidates each reference into what the value *owns elsewhere*: an element
   or a slice of a `List`, the value of an `Optional`, the bytes of a `String`, a reference to
   a value of a `Dict`. Using one afterwards is `invalidatedReference`:
   - `print(g[][0], g[][1])`, `g[][0] + g[][1]`, `print(g[][0], len(g[]))` on a
     `Mutex[List[Int]]` are rejected (`pa_named_*`), and with `m.lock()[]` twice in place of
     `g[]` too (`ex_element_two`). They do not wait;
   - an element on the left is located first, so `g[][1] = g[][0] + 2`,
     `g[][1] = Int(g[][0]) + 2`, `g[][0] = len(g[])` and `g[][0] += len(g[])` are
     rejected (`pa_named_element_*`, `pa_element_*`, `pa_set_from_length`,
     `pa_add_from_length`);
   - `ref x = g[][0]`, then any use of `g`, then `x` (`pa_list_element_ref*`,
     `pa_guard_passed_read`). With `m.lock()[].xs[0]` and a later `m.lock()[].n`
     it is the same (`pa_struct_list_*`).
10. It does not touch the value itself, its fields, and the elements of an
    `Array` or a tuple: `print(g[][0], g[][1])` works on these
    (`pa_array_two_elements`, `pa_tuple_named_two`, `pa_field_from_field`).
    `d[k]` on a `Dict` is a getter that runs in its turn, when it is read, so
    `print(g[][1], g[][2])` works on one (`pa_dict_named_two`). A
    guard of another mutex changes nothing here (`pa_other_*`,
    `pa_one_guard_two_lists`), unless both are elements of one list
    (`pa_guards_of_list_of_lists`).
11. The way round is one reference to the value, `ref v = g[]` and then `v[0]`,
    `v[1]`, or a value: `var x = g[][0]`, or a print of `Int(g[][0])`
    (`pa_value_ref_*`, `pa_element_var_then_set`, `pa_print_int_elements`).
12. Two arguments of one call may not reach overlapping parts of one mutex when one of them
    can change it: `argumentExclusivity`. A guard always reaches all of it, and always can, so `both(m.lock(), m.lock())`
    is rejected and does not wait, for read and `var` parameters
    (`pa_two_guards_call_var`, `ex_binary_guard_args`). So are a guard beside its mutex
    (`pa_guard_and_mutex*`), `f(g[], g)`, two scoped locks of one lock
    (`pa_scoped_*`), and `self.note(g[])` with `mut self` that owns the mutex
    (`pa_method_passing_value`).
    - Two fields of the value do not overlap, nor do two elements of a tuple. So `swap(g[].x, g[].y)` and
      `swap(g[][0], g[][1])` work, as they do on a variable (`pa_swap_fields`, `pa_swap_tuple`,
      `pa_field_and_read_*`), though each `g[]` is a call that takes the guard: that call is over
      before the other argument is used. One field twice, a field beside `g[]`, `g` or `m`, and
      two elements of an array or a list are rejected (`pa_swap_same_field`, `pa_value_and_field`,
      `pa_field_and_guard`, `pa_field_and_mutex`, `pa_swap_array`, `pa_swap_list`).
    - Guards of two mutexes have two types, so `swap(g, h)` is `typeMismatch`, and
      `swap(g[], h[])` works (`pa_swap_guards_two_mutexes`).
    - All elements of one list or array of mutexes have one origin. So two guards
      of `ms[0]` and `ms[1]` can live side by side, and `g[] += h[]` works, but
      `swap(g[], h[])`, `both(g, h)` and `[ms[0].lock(), ms[1].lock()]` are
      rejected (`pa_list_*`, `pa_array_*`, `pa_guards_of_one_list`). Mutexes in
      two fields or two `ArcPointer`s are separate (`pa_fields_two`,
      `pa_arc_two_guards`).
    - `ms.append(..)` while a guard of `ms[0]` lives is `invalidatedReference`
      (`pa_list_append_while_held`, `pa_scoped_list_append_inside`).

**C. Smaller points.**

13. A closure that captures a guard uses it, so the lock is held until its last
    call (`li_closure_*`). A guard may be set later, or on two paths
    (`li_late_guard*`), and given away on one (`li_moved_on_one_path`).
14. A guard in a field, a list, a tuple or an `ArcPointer` ends with the whole
    of it, so another field that is used later keeps the lock (`li_holder_*`,
    `ex_guard_*`). `_ = h.g^` does not end it then, and `var k = h.g^` is
    rejected while `h` is still used (`li_field_moved_var_guard`).
15. A raise ends the guards that no handler uses before the handler or `finally`
    runs (`li_finally_locks`, `li_try_else`, `li_raise_in_*`).
16. A guard with no name can't be passed `mut` (`er_mut_temporary_guard`), and
    neither can a mutex in `for m in ms` be locked: over an array `m` can't be
    changed, and a `List` of a type that does not copy has no loop
    (`pa_loop_array_of_mutexes`, `pa_mutex_list_loop*`).
17. At compile time a `SpinWaiter` can't be made, and `lock` fails even for the
    owner -1, but only if it runs (`ty_comptime_*`). Making a scoped lock, its
    `__exit__`, and `unlock` work. A constant lock needs `materialize`.
18. `is_trivially_deinitable` is `True` of the spin lock and the scoped lock only, and
    `is_trivially_movable` of all five (`ty_trivial`; `ty_conforms` has the
    traits). A spin lock, a waiter, a scoped lock and a guard take 8 bytes, and a
    mutex 8 more than its value (`pa_size`, `ty_guard_size`).
19. With two errors, the settled [order](../error-order/README.md) holds
    (`er_*`): a change through a guard with no name and `argumentExclusivity`
    are type errors, and come first in the whole program. `invalidatedReference` is a
    flow error and comes later, in the order of the body with `uninitializedUse`,
    but before the failure of a constant. A function that nothing calls is checked too.
20. A thread that ends does not free its spin lock (`tm_worker_ends_holding_spin`).
    `main` that raises ends the program, although others wait
    (`tm_main_raises_while_waiting`).

## Predictions

- **Operations.** `random_e*` are programs with one thread, whose operations nest
  guards with and without names to a depth of two. A script that applies part A
  gave the output of 140 of 140. The first version had 1 of the first 40 wrong: it held a
  named guard to the end of its statement, but it ends after its last use inside
  the operation. The compiler was right by the rule.
- **Threads.** `random_t*` have 2 to 6 threads that share three mutexes, three
  spin locks, a list and a maximum, with nested locks, errors, loops and moved
  guards. All results are the same in every order. 30 of 30 were right.

## Not recorded

- `for x in g[]: g[].append(3)` is accepted, and `x` is then read from freed
  memory.
- What happens after `raise` in `main` while it holds a mutex: the guard lets go first,
  so a waiting thread may still print.

## What the model lacks

As in [locks](../locks/README.md#what-the-model-lacks), each of these also fails with a struct of the program, and
names #2501:

- A struct whose type has an origin, moved into an `ArcPointer`, a closure or `swap`
  (`ex_owned_pointer_guard`, `li_closure_owns_guard`, `li_swap_guards`).
- `a or f(x)` where `a` is a reference into `x` through a temporary, which dies too late
  (`ex_or_value`).
- `len(s.bytes())` where `s` is a reference that a getter gives (`ex_dict_store_text_key`).
- Two fields or tuple elements to change through two calls that give a reference (`pa_swap_fields`,
  `pa_swap_tuple`, `pa_field_and_read_field_text`; without a lock `sp_getter_*` of
  [functions](../functions/README.md)). The model rejects them.
- `sort(g[])`: the model rejects what a call or a pointer gives (`pa_sort_ints`; `rf_*` of [sort](../sort/README.md)).
  `ref v = g[]` and `sort(v)` work.
- `{1}` for a type whose initializer has a `where`, as `var m: Mutex[Int] = {1}` (`ty_braces_*`; `br_*` of
  [conditional-conformance](../conditional-conformance/README.md)).
- `swap(g, h)` of two types that differ in their origins has another class (`pa_swap_guards_two_mutexes`;
  `sp_other_origins` of [functions](../functions/README.md)).
- Three errors: `Mutex[T]()` for a `T` that may not be `Defaultable`
  (`ty_generic_default_missing`), a reference that outlives a moved value
  (`pa_guard_moves_with_element_ref`), and a slice of a text beside another reference to it (`pa_text_slice`).
