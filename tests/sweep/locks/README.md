# Feature: locks

The feature of #2510
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
types `BlockingSpinLock`, `BlockingScopedLock` and `SpinWaiter` of
`std.utils.lock`, and `Mutex` and `LockGuard` of `std.experimental.sync`. It
builds on [atomics](../atomics/README.md) and
[threads](../threads/README.md), and combines them with branches, loops,
`with`, `try`, fields, lists, `Optional`, `ArcPointer`, generic code and
transfers. A second folder, [lock-guards](../lock-guards/README.md), has more
probes of the same feature, and says in full when a guard lets go inside an
operation and what two references into one mutex may do.

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was that each of the five types is an ordinary struct, and that a
guard lets go when the usual rules end its life. The probes confirmed it. The
surprises were point 7, a guard with no name gives its value for reading only,
and point 14, `g[]` counts as a change of the whole mutex.

**The spin lock.**

1. `BlockingSpinLock()` has one field, `counter`, an `Atomic[Int64]` with the
   number of the owner. It holds -1, `BlockingSpinLock.unlocked`, while the
   lock is free (`sp_new`). `UNLOCKED` is an old name of it
   (`sp_deprecated`).
   - `l.lock(owner)` waits until the lock is free, then stores `owner`. The
     owner is an `Int`, and any number will do (`sp_owner_*`). So
     `l.lock(-1)` on a free lock leaves it free (`sp_owner_minus_one`), but it
     still waits on a taken one (`ex_spin_minus_one_waits`).
     Another type is `typeMismatch` (`sp_owner_int64`, `sp_owner_str`), and
     `1.0` is `violatedConstraint`, as for any `Int` (`sp_owner_float`).
   - `l.unlock(owner)` frees the lock and gives `True` if `owner` is the number
     in it. If not, it changes nothing and gives `False` (`sp_lock_unlock`). No
     one checks who calls it: any thread that knows the number can unlock
     (`th_spin_unlock_by_other`).
   - The lock is not recursive. A second `lock` waits, also with the same owner
     (`st_spin_twice`, `th_spin_same_owner`).
   - Nothing but `unlock`, or a store to `counter`, frees it. A `return`, an
     error or the end of a scope does not (`sp_try`, `sp_branch`).
2. `BlockingScopedLock(l)`, or `BlockingScopedLock(Pointer(to=l))`, refers to a
   lock that can be changed (`sc_param_read`, `sc_pointer_read`,
   `sc_temporary`). Making it takes no lock (`sc_named`, `sc_statement`).
   - `with` calls `__enter__`, which locks with the address of the scoped lock
     itself as the owner, and `__exit__`, which unlocks with that address
     (`sc_with`, `sc_enter_owner_address`). `__enter__` gives nothing, so
     `as g` is `None` (`sc_with_as`, `sc_with_as_use`).
   - The block frees the lock on each way out: its end, `return`, `break`,
     `continue` and an error, which goes on (`sc_return`, `sc_break`,
     `sc_raise*`). The values of the block end before that (`sc_values_die`).
     One `with` can hold several locks (`sc_two`, `ms_raise_second_with`).
   - It has no destructor. After `__enter__` alone the lock stays taken
     (`sc_enter_no_exit`). After a move `__exit__` has another address, and
     frees nothing (`ms_guard_moved_exit`).
   - `__exit__` when the owner is another one does nothing (`sc_enter_exit`,
     `sc_lock_other_inside`, `sc_reassign_inside`).
   - It moves (`sc_move`), and keeps the lock alive until `__exit__` has run
     (`sc_lives`, `sc_lock_dies_after`, `ow_scoped_last_use`).
   - `g.lock` is the pointer and `LockType` the type `BlockingSpinLock`
     (`sc_lock_field`, `sc_lock_type`). Its one parameter, `origin`, is given
     only by its keyword (`sc_origin`, `sc_origin_kw`).
3. `SpinWaiter()` has one method, `wait()`, which lets some time pass and gives
   nothing (`wa_wait`, `wa_result`). It changes the waiter, so
   `SpinWaiter().wait()` and `wait` on a `read` parameter are `immutablePlace`
   (`wa_temporary`, `wa_param_read`). Its field `storage` holds the state of the
   runtime, so a program can say nothing about its value (`wa_storage`).

**The mutex.**

4. `Mutex[T](v)` owns `v`, which moves in once (`mu_value_unused`). `T` can be
   left out (`mu_infer`), and `v` converts as an argument does (`mu_convert`).
   It has no name, so `value=` is refused (`mu_kw`). `Mutex[T]()` holds `T()`
   if `T` is `Defaultable` (`mu_default`, `mu_default_none`), also if `T` does
   not move (`mm_not_movable_default`). `Mutex[T](v)` and a move of the mutex
   need a `T` that moves (`mm_not_movable`, `mm_not_movable_move`), and every
   `T` must be `Deinitable` (`mm_no_deinit_type`).
   - The value ends with the mutex (`mu_value_dies`), and moves with it
     (`mu_mutex_move`).
5. `m.lock()` waits until no guard holds `m`, and gives a
   `LockGuard[T, origin_of(m)]`. `LockGuard(m)` does the same (`gu_direct`).
   `m` must be a place that can be changed (`mu_param_read`,
   `mu_field_read_self`, `mu_temporary`).
6. The guard lets go when it ends, and it ends as any value does: right after
   its last use, not at the end of its block.
   - So `g[] = 1` and then `m.lock()` works, with `g` still in scope
     (`mu_relock`, `gu_discard_keep`, `th_guard_in_scope_unused`). A guard that
     is never used lets go at once (`mu_guard_unused`, `mu_guard_discarded`).
     A later `_ = g` holds the lock until there (`st_guard_keep`,
     `th_mutex_held_waits`).
   - A reference or a pointer to the value counts as a use
     (`mu_guard_ref`, `st_ref_kept`, `st_pointer_kept`). A reference to an element
     of a list does too, but point 14 limits it.
   - In a loop or a branch it ends where it is not needed any more: on the path
     that does not use it (`mu_guard_branches`, `st_if_block`), and after the
     loop if an iteration uses it (`st_loop_guard_outside_bump_inside`).
   - `return` and an error let go (`mu_guard_early_return`,
     `mu_guard_raise`, `mm_try_guard_dies`).
   - It moves, and only its last owner lets go (`gu_move`, `gu_give`,
     `gu_result_var`, `st_drop_moved`). In a struct, a list or an `Optional` it
     ends with that (`gu_field`, `gu_list`, `gu_optional_clear`).
   - `g = m.lock()` works if the old guard is not used in between, since it has
     ended by then (`gu_assign_new`, `gu_assign_other`).
   - `m` lives as long as its guard (`gu_keeps_mutex_alive`), and cannot be
     transferred before the guard's last use (`mu_move_while_locked`). It can be
     assigned, and `g[]` is then the new value (`mu_reassign_while_locked`).
7. `g[]` is the value, as a reference that lives no longer than the guard
   (`gu_return_ref`). It can be changed if the guard can. A guard with no name
   is a temporary, which cannot be changed, so `m.lock()[] += 1` and
   `m.lock()[].append(x)` are `immutablePlace` (`mu_*_tmp`, `gu_ref_keeps`,
   `mm_mut_arg_through_temporary`, `mm_write_through_read`). Reading works:
   `print(m.lock()[])`. Through a `read` parameter the value is for reading only
   too (`gu_param_read_write`).
   - The docs of the two types have `counter.lock()[] += 1` as an example
     (`mu_docs_example`), and one with a variable called `guard`, which is a
     keyword. Neither compiles, and the second is a syntax error, which has no class
     and no probe
     ([issue-2510-mutex-docs.json](../../../docs/conformance/compiler-bugs/issue-2510-mutex-docs.json)).
   - The value cannot be taken out (`mu_take_value`), but it can be assigned,
     swapped and copied (`mu_assign_moves`, `mm_swap_out`, `mu_copy_value`).
8. The guard of `m.lock()[]` inside a larger expression ends as a temporary
   does, by the [five steps](../operand-order/README.md) of an operation: all
   nested calls run first, then the references are read, then the operation runs.
   - So it is held while the later arguments are evaluated, for a `var` parameter
     and one that converts too. `print(m.lock()[], m.lock()[])`,
     `m.lock()[] + m.lock()[]` and `f(m.lock()[], bump(m))` wait for ever
     (`st_two_in_print`, `st_two_in_sum`, `st_call_two`, `ex_var_arg`). The other
     order works (`st_call_two_swapped`).
   - While the function runs, it is held only if the value is taken by reference, as
     a `String`, a generic `T` and what `print` gets are. An `Int`, a copy for
     `var` and a converted value are read before that (`ex_int_param`,
     `ex_text_param`, `ow_guard_int_argument`, `ow_guard_text_argument`).
   - `Int(m.lock()[])`, `-m.lock()[]`, a method that gives a new value, an
     index of a list, a condition, an arm of a conditional, a comparison before
     `and` and the first comparison of a chain end it (`st_int_copy`,
     `st_negate`, `st_method_of_value`, `mm_two_values_index`, `st_if_inside`,
     `ex_ternary_*`, `st_and`, `st_comparison_chain`).
   - A guard given as a `var` argument belongs to the function, and ends at its
     last use there. One given to read is held until the call returns
     (`st_inside_callee`, `st_inside_callee_read`).
   - A list, a tuple and a t-string hold it until they are made, or printed
     (`st_list_literal`, `st_tuple_literal`, `st_text`, `gu_fstring`). An element
     that is converted lets go at once (`ex_list_optional`).
   - `for x in m.lock()[]` holds it until no iteration can follow and `x` is not
     used any more (`st_for_lock_inside`, `ex_loop_break_in_body`), and
     `with m.lock()[]` until `__exit__` has run (`ex_with_value`).
   - The `ow_guard_*` probes have a guard written in the program, with the same
     members, that prints when it ends. They show each of these ends directly.

**All five.**

9. They are structs like any other. They move and do not copy, and a struct with
   such a field has no copy of its own (`*_copy*`, `*_move*`, `*_field*`). They
   have no `print`, `==`, `hash`, `Bool` or other operator. Only
   `BlockingScopedLock` works with `with` (`gu_with`, `mu_with_mutex`,
   `sp_with_direct`). `ms_conforms` and `mm_conforms` list their traits.
10. `std.utils` has the three names of `std.utils.lock` too. `Mutex` is in
    `std.experimental.sync` and in its module `mutex`, `LockGuard` only in the
    module (`na_*`). No name is there without an import.
11. At compile time `BlockingSpinLock()`, `unlock` and making a
    `BlockingScopedLock` work (`co_spin_new`, `co_spin_unlock`,
    `ty_comptime_scoped_*`). Running `lock`, and making a `SpinWaiter` or a
    `Mutex`, are `failedEvaluation` (`co_spin_lock`, `ty_comptime_waiter`,
    `co_mutex_new`, `mu_comptime_used`). A constant that nothing uses is not
    computed (`mu_comptime`).

**Several threads.**

12. While a thread holds a lock, no other gets it, so nothing that all threads
    do under the lock is lost (`th_*_count`, `mt_critical_section`). What a
    thread did before it let go, the next owner sees, also in plain memory
    (`th_mutex_poll`, `th_spin_publishes`, `th_queue`). Which of the waiting
    threads is next is not said.
13. A thread that waits does not hold back the others. If the lock is never
    free it waits for ever, and the program ends when `main` returns or raises, or
    a thread calls `exit` (`th_never_free_*`, `tm_main_raises_while_waiting`). A
    thread that ends keeps its spin lock taken (`tm_worker_ends_holding_spin`). The `st_*` probes use this: a second thread
    prints `waits for ever` and ends the program after a second. Two
    threads that wait for each other's lock wait for ever too
    (`st_two_locks_crossed`).

**Two references into one mutex.**

14. A guard can change all of its mutex, so `m.lock()`, and every call that takes
    `g`, `g[]` included, is a change of the whole mutex. This follows from the rules of
    [origins](../origins/README.md), and has two results
    ([lock-guards](../lock-guards/README.md#rule), part B):
    - A reference into what the value owns elsewhere, such as an element of a
      `List`, the value of an `Optional` or the bytes of a `String`, is
      `invalidatedReference` after it. So `print(g[][0], g[][1])` and
      `g[][1] = g[][0] + 2` are rejected on a `Mutex[List[Int]]`
      (`pa_named_two_elements`, `pa_named_element_set`). With `ref v = g[]` and
      `v[0]`, `v[1]` they work. Fields, tuples and arrays are not affected.
    - Two arguments of one call that reach one place of a mutex, one of them a guard, a
      scoped lock or `g[]` to change, are `argumentExclusivity`: `both(m.lock(), m.lock())`,
      `f(g, m)`, and `swap(g[], h[])` for two mutexes of one list
      (`ex_binary_guard_args`, `pa_guard_and_mutex`, `pa_list_swap_values`).

**Locks of C.**

15. `pthread_mutex_*` of C does between threads what a `Mutex` does.
    `pthread_mutex_lock` waits until the lock is free and gives 0
    (`cm_waits`, `cm_two_wait`, `cm_never_free`), and `pthread_mutex_trylock` gives 16
    at once when it is taken (`cm_try_taken`, `cm_try_poll`). What a thread did before it
    unlocked, the next owner sees (`cm_count`, `cm_beside_mutex`).
16. A lock of C is 40 bytes, and nothing else is known of it. All 0 is a lock that is free, so
    unlocking leaves no trace (`cw_words`, `cw_all_free`), a copy is a lock of its own with the
    same state (`cw_copy_*`), and memory of any type will do (`cw_bytes`). `c_state` prints
    the bytes as numbers of four after each call:

    | Number | Meaning |
    | --- | --- |
    | 0 | 0 while the lock is free, 1 while it is taken, or 2 once a thread has waited |
    | 1 | how often its owner holds a lock of the kind 1 |
    | 2 | the owner, a number of the machine; for `main` that of the process (`cw_owner`) |
    | 3 | the owners, 1 or 0 |
    | 4 | the kind |
    | 5 | for the kind 3 only: how often a thread that waited looked, before it slept |

    - The **kind** is 0, or the number that the second argument of `pthread_mutex_init` leads to
      (`cs_1*`, `cs_2*`). Its owner can take a lock of the kind 1 again, and frees it with
      as many unlocks (`cw_recursive_*`). A second `pthread_mutex_lock` of the owner gives 35 on
      the kind 2 (`cw_checking`), and waits for ever on the kinds 0 and 3. A program can write the
      kind itself, and only `kind mod 128` counts (`cn_kind_128`). On 4 to 15, and most others, all but
      `destroy` and `init` give 22 (`cs_4ltud`, `cs_kind_unknown`). 16 to 19, 32 to 35, 48 to 51 and
      64 to 67 are special locks (`cn_kind_special`).
    - **Unlocking** a lock of the kind 0 or 3 always gives 0, also from another thread
      (`cw_unlocked_by_other`) and when it is free. The latter makes number 3 less than 0
      (`cs_uultu`). On the kinds 1 and 2 only the owner can, and others get 1.
    - **`pthread_mutex_destroy`** gives 16 and does nothing while number 3 is not 0, so on a taken lock
      (`cs_ldudltu`, `cw_destroy_waited`), and after one unlock too many (`cs_uudu`). Else it gives 0 and
      sets the kind to -1. After that locking, trying and unlocking give 22, until
      `pthread_mutex_init` makes the lock new (`cs_dltui`).
    - `cn_lock`, `cn_try`, `cn_unlock` and `cn_destroy` run each function on up to 144 states for each of 16 kinds,
      also states that only the program can write.
17. **What a call touches** (`ho_*`). Each reads the kind. Beyond that:
    - Taking the lock writes numbers 0, 2 and 3, and freeing it too, with an exchange of number 0 as its last
      access. So the next owner knows of the whole unlock, and may replace, move, read or free the
      mutex at once (`ho_replace`, `ho_take_value`, `ho_c_copy_after`), as the last of several users
      does (`ho_last_frees`, `ho_c_last_frees`, `ho_spin_last_frees`).
    - A thread writes 2 to number 0 and nothing else while it waits, and a `trylock` in vain only reads. So the owner may
      read the other numbers meanwhile (`ho_c_owner_reads*`, `ho_c_try_while_owner_reads`).
    - On the kind 3 a thread that has to wait also reads number 5, and writes it once it has the lock (`fr_kind_3`).
      Its value depends on the clock, and the model gives a possible one.
    - The first use of new memory is no more than that use. So threads may be the first to touch a lock in memory from
      `calloc` or `mmap`, each may make its own lock in one block of `malloc`, and data may lie beside the lock
      (`fr_*`).
    - These are the instructions of the C library of Linux (glibc 2.44). Reading number 0 while a thread waits is a
      race, and so is clearing the lock without having taken it. Such programs have no result, so
      `MojoGrimoireTest/Interp/LockRaces.lean` has them.

## Predictions

A script that applies points 1, 2, 5, 6 and 8 gave the output of 80 of 80 random
programs with one thread, two mutexes, two spin locks and guards in branches,
loops and `with` blocks. 48 of them wait for ever, each where the script said.
The `random_*` probes are 24 of the 80.
[lock-guards](../lock-guards/README.md#predictions) has two more kinds: guards inside
operations, and several threads.

## Not recorded

- **A program in which every thread waits for a lock** does not end, so it has
  no result. The `st_*` probes show such cases with a thread beside them that ends
  the program.
- **Memory used too late.** `_ = l` after the last join does not keep a
  `BlockingSpinLock` or an `Atomic` in its place at `-O0`, so a thread that still
  waits for it finds other data there. The probes read the lock after the join
  instead (`th_spin_same_owner`).
- **Memory that is gone.** When the mutex is a `var` parameter, the compiler destroys it
  before a guard whose last use is in the same statement, so the guard lets go of a mutex
  that is gone, a compiler bug
  ([issue-2510-var-parameter.json](../../../docs/conformance/compiler-bugs/issue-2510-var-parameter.json)).
  A field of `self` ends too early in the same way in `__deinit__(deinit self)`.
  The same happens when `main` returns, and destroys its mutex, while another thread waits for it.
- **A compiler bug.** At `-O3` `main` can miss that a function changed a
  list through its address. It needs no lock
  ([issue-2510-address-argument.json](../../../docs/conformance/compiler-bugs/issue-2510-address-argument.json)).
- What depends on the order: which waiting thread is next, and the address that
  is the owner of a scoped lock.
- `unsafe_try_lock`, `unsafe_lock` and `unsafe_unlock` belong to the hidden
  `_mtx`. `mu_private_*` and `mt_waits_for_two` record what they show of a
  guard.

## What the model lacks

All name #2501. Each but the special kind also fails without a lock, so it breaks a rule of another feature:

- An origin in the brackets of a type that stands as a value, `conforms_to(V[origin_of(m)], Movable)`
  (`mm_guard_conforms`; `ty_conforms` and `ty_trivial` of lock-guards).
- `sort(g[])`, `swap(g[].x, g[].y)`, `swap(g, h)` and `{1}` for a `Mutex[Int]`, all in
  [lock-guards](../lock-guards/README.md#what-the-model-lacks).
- Bytes that a function of C writes into new memory for an `Array`, as `pthread_mutex_init` does there
  (`cw_init_fresh`; `fm_array` of [c-library](../c-library/README.md)).
- A special kind of lock, which ends outside the subset (`cn_kind_special`).
- Two threads that use two parts of one number race (`ho_c_second_number_while_waited`, for a lock in an `Array` of `Int64`;
  `halves_of_a_number` of [threads](../threads/README.md)).
- `{}` for the parameter of a struct that is `Defaultable` itself (`mu_dict`, `mu_dict_tmp`),
  and `T()` for the type of `None` (`mm_never`).
- `x[]` on a struct with no `__getitem__` has another class (`mu_subscript`, `sp_subscript`).
- `M.lock(m)`, where what `M` conforms to depends on its parameter (`mu_static_call`), and a type that is a
  member of a value, `g.LockType()` (`sc_lock_type_value`).
- A function whose result is a reference that a getter of its field gives (`gu_struct_with`).
- The name of a type with an origin, `LockGuard[{}, SIMD[DType.int, 1], {}, {0}]` (`nm_guard`, `nm_scoped`, and
  `on_*` of [reflection](../reflection/README.md)). The model stops outside the subset there.
