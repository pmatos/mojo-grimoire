# Types that name a variable in their brackets

A part of the feature *pointers and origins* (#1822), whose README is in [pointers](../pointers/README.md), found with the
views of a file descriptor (#2509). A value may be made with its type written out, and the type may name a variable that
no argument mentions: `V[origin_of(a)](raw=1)`, `V[origin_of(a)].make(1)` or the empty list `List[V[origin_of(a)]]()`. The
probes `no_*` ask how long `a` lives then.

## Rule

Nothing in the value leads to `a`. Yet its type says that it may point to `a`, so what is done with the value counts as a
use of `a`.

1. **Given to a call, the value uses `a`** until the call ends. In

   ```mojo
   print("start")
   print(f(V[origin_of(a)](raw=1)))
   print("end")
   ```

   `a` dies after `f` is done and before its result is printed (`no_call_alone`). A temporary value of the same call
   dies before `a`.
   - **What counts as a call**: an argument by any convention, an operand of an operator, a receiver, `print`, `len`, an
     element of a list or a tuple (`no_method_*`, `no_operator_right`, `no_print_struct`, `no_len_*`, `no_in_*`).
   - **In a larger expression** `a` dies with the last call that uses it, not with the line (`no_call_in_*`,
     `no_two_calls_*`, `no_print_order`). In `f([V[origin_of(a)](raw=1)]) + f(…)` it is the first `f`
     (`no_held_two_lists`).
2. **Stored in a variable, the value uses `a`**, whether the variable is declared or assigned, and also when nothing reads
   it afterwards (`no_call_bound`, `no_unread_register`, `no_assign_*`). Later uses of `a` are those of the variable.
3. **The end of the value uses `a`**, unless its struct is `TrivialRegisterPassable`. So `a` outlives a struct `W` whose
   value is thrown away or of which one field is read (`no_discard_struct_end`, `no_field_struct_end`, `no_field_text`,
   `no_static_discard`).
4. **These are no uses**, so that `a` dies before the line when nothing else needs it:
   - a `TrivialRegisterPassable` value that is thrown away (`no_discard_register`), or of which only a field is
     read that holds no pointer (`no_field_register`, `no_static_field`);
   - a static method whose result has no origin, `Y[origin_of(a)].cnt()` (`no_static_no_origin`);
   - a type as an argument in brackets, `gen[V[origin_of(a)]]()` (`no_type_argument`).
5. **A use needs `a` to hold a value.** When `a` was moved away or never set, a use by rule 1 is `uninitializedUse`
   (`no_moved_call`, `no_moved_print`, `no_unset_owner`). Where the value is stored, or only its end uses `a`, the error is
   `partiallyDestroyed`, "value 'a' cannot be consumed, because it is used later" (`no_moved_bound`,
   `no_moved_discard_end`, `no_moved_field_end`). What is no use is fine after a move (`no_moved_discard`, `no_moved_field`).

In the model, `Slots.written` gives the places that such a type names to the live places of a statement, and
`requireWritten` and `requireOwners` check that they hold a value.

## Behind by a rule of another feature

`no_param_generic` is behind under #2501: a generic function, `def g[T: Copyable](x: T)`, that finds `T` from its argument
does not take a struct whose origin is a variable. It fails for a variable `v` of that type too, and is fine when the
call names the type, `g[V[origin_of(a)]](…)`.
