# Feature: types that must be destroyed explicitly

A feature of the rule loop (#2051)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
A struct that writes `not Deinitable` in its list of traits opts out of
being destroyed by Mojo itself: the program must end each of its values
with a call. The feature has four folders. This one covers where a
program loses such a value; [explicit-containers](../explicit-containers/README.md)
what holds one, [trait-opt-outs](../trait-opt-outs/README.md) how a struct
opts out of a trait, and [struct-lifecycle](../struct-lifecycle/README.md)
the other forms of a struct's life.

## Rule

This rule explains the recorded result of every probe in this folder. The
first hypothesis said that such a value must be consumed on every path.
The probes made it sharper: what counts is where Mojo would have destroyed
the value, by the rule of [destruction](../destruction/README.md).

1. **One rule.** A program is rejected, `missingExplicitDestruction`,
   exactly where Mojo would itself destroy a value whose type is not
   `Deinitable`, on any way through the function. In all else such a
   program runs as the destruction rule says (`a_basic`, `f_two_fields`).
   A value ends otherwise only when it moves: `x^` as the receiver of a
   method that takes `deinit self` or `var self`, as an argument of a
   `var` parameter, or into a new owner (`a_take`, `a_return_local`). The
   `^` must be written, since a last use without it is a copy (`a_nocaret`,
   `a_take_plain`: `implicitCopy`); a copyable type's last use as the
   source of a copy leaves the original to die
   (`trait-opt-outs/d_icopyable_lastuse`).

2. **Where a value is lost.** Mojo would destroy
   - a variable or `var` parameter after its last use, or at once when
     nothing uses it (`a_abandon`, `a_unused`, `a_param_var_lost`), also when
     that use returns a part of it (`v_return_part`, `v_return_part_param`; not
     of a borrowed one: `v_return_part_borrowed`);
   - a value that no variable holds, after the operation that borrows it:
     an argument, a receiver, an operand, a condition, what `print` takes,
     or a struct of which one field is read (`a_temp_borrow`,
     `a_field_temp`, `p_add_chain`, `p_bool_temp`, `p_chain_temp`), and what a statement discards, `_ = x^` too (`a_temp`,
     `a_mk_underscore`, `a_underscore_move`);
   - the old value that an assignment replaces: a variable, a field, an
     element, or what a `ref` names (`a_reassign_lost`,
     `f_field_assign_lost`, `s_ref_reassign`);
   - a value on a path that does not consume it: a branch, an early
     `return`, a `break` or a `continue` (`b_if_one`, `b_early_return`,
     `b_break_lost`, `b_continue_lost`, `z_loop_break_lost`);
   - a value that is alive while a call may raise, unless each way out
     consumes it (`c_raise_lost`, `c_raise_try_close_body`, and
     `c_raise_try_close_in_both`, which is accepted). That holds for the
     arguments made before a later one that raises (`s_raise_in_arg_later`,
     `n_args_raise`), and not for a value that the call itself makes or
     takes (`c_raise_ctor`, `n_raise_callee_owned`);
   - the value of `with ... as x`, and a typed error that a handler does
     not consume (`n_with`, `n_error_type`).

3. **Where it is not.** A way that never leaves the function needs no
   call: `exit()` and `abort()` (`n_exit`, `n_abort`), code that cannot be
   reached (`o_dead_code`, `s_dead_branch`), the other side of
   `if True:` (`b_if_const`), and a `while True:` whose body uses the value
   (`q_loop_infinite_used`, `q_loop_infinite_partly`). One whose body does
   not use it loses it, where the loop starts (`q_loop_infinite_after`,
   `n_while_true`), even a value that the function only borrows
   (`q_loop_infinite_borrowed`, `q_loop_infinite_borrowed_used`). A variable that never gets a value has none to lose
   (`a_decl_never`), nor has one that gets it on a path that also consumes
   it (`b_decl_one_path`), nor has a `None` whose type nothing says
   (`g_none_untyped`).

4. **Inside the type.** In a method that takes `deinit self`, `self` is
   taken apart: each field dies on its own, so a field that is not
   `Deinitable` must be consumed on every path (`f_field_not`,
   `f_field_not_lost_inner`, `f_two_fields_lost_a`, `f_deinit_branch`), and
   `self` itself needs nothing (`f_two_fields`). `self^` may go
   on to another such method (`f_deinit_self_forward`). A method that takes
   `var self` holds an ordinary value (`trait-opt-outs/d_var_self_lost`). In an
   initializer, an error that leaves while `self` is partly built destroys
   the fields it has one by one, and so loses only a field of such a type
   (`z_init_partly`, `z_init_partly_field`); once every field is set, it
   loses `self` (`c_raise_ctor_late`, `z_init_whole_self`). To move a field
   out elsewhere, or a field of a field, is `partiallyDestroyed`
   (`f_close_field_outside`, `f_nested`), unless it is filled again
   (`f_close_field_refill`).

5. **What holds one.** A struct with a field that is not `Deinitable` must
   opt out too or declare its own `__deinit__` that consumes it
   (`f_field_not`, `f_field_own_deinit`); otherwise "field 'x' has
   non-'Deinitable' type" is `recursiveStruct` (`f_field`,
   `f_field_plain_decl`). What the library's containers do is in
   [explicit-containers](../explicit-containers/README.md).

6. **Type parameters.** In a generic function a value of `X` has only what
   the bound of `X` gives: under `AnyType`, `Movable` or `Copyable` it must
   be consumed, and the function is checked once, called or not
   (`g_anytype_var_lost_uncalled`, `g_movable_lost`, `g_movable_pass`,
   `q_trait_default_lost`), also where a `comptime if` proves more for one
   branch (`g_comptime_if`). The same holds of the default methods of a trait
   in a program with compile-time code (`k_comptime_default_lost`,
   `k_comptime_default_own`, `k_comptime_default_mut`), while the branch that a
   `comptime if` drops loses nothing (`k_comptime_if_return`). A type that opts out of a trait does not
   fit a bound that needs it (`struct-lifecycle/g_deinitable`: `typeMismatch`). `B[X](K where
   c)` is `Deinitable` for the parameters for which `c` holds
   (`g_struct_cond`, `g_struct_cond_lost`), by the rule of
   [conditional conformance](../conditional-conformance/README.md#rule).

7. **`match`.** A value that a `match`, an `if case` or a `guard` reads still
   needs its end on each way (`u_scalar`, `u_scalar_lost`, `u_guard_lost`,
   `u_if_case`, `u_union_read`). `match x^` may take a tuple apart, whose
   parts then need their ends (`u_tuple`); a case that names no part loses the
   value (`u_tuple_lost`), as every case of an `Optional` does
   (`u_optional_take`). It never
   takes a struct or a union apart that opts out: a `var` there is a copy
   (`u_struct_take`, `u_struct_take_plain`, `u_union_take`), and the value is
   lost (`u_union_ref_lost`). A union that holds such a value must opt out
   (`u_union_field`, `u_union_list`, `u_union_tuple`, `u_union_optional`:
   `invalidCase`; `u_union_opts_out` runs). The cases are checked in order, and
   for each this comes before the check that it can be copied
   (`u_union_copy_*`).

8. **Closures and traits.** The body of a nested function follows the same
   rule (`y_nested*`). A closure that captures such a value by `var` has a
   field that cannot be destroyed (`y_capture_moved*`: `recursiveStruct`); by
   reference, the value stays with the outer function (`y_capture_*`). A
   requirement of a trait has no body, so its `var` parameter is not lost
   (`y_closure_takes`, `z_require_*`), while a default method loses one that it
   does not end, called or not (`z_default_*`).

9. **Order of errors.** Errors of names and types, a missing `return` and
   exclusivity come first (`o_type_after`, `o_missing_return`, `o_excl`).
   In one function the uses of what holds no value follow
   (`o_lost_then_uninit`, `o_mut_param_lost_uninit`), then values lost, in
   the order of the ways out (`o_two_order`), then `partiallyDestroyed`
   (`o_lost_partly`, `o_partly_lost`). Functions go in the order of the
   text (`o_two_funs`, `o_two_funs2`).

## Status

`behind.json` lists the probes on which the model is behind. The model does not lose a value
that the function only borrows (`q_loop_infinite_borrowed`): that the compiler does is
likely a mistake of its own (#177, `docs/conformance/compiler-bugs/issue-2051.json`).
After `Pointer(to=o)` of an `Optional` that opts out, the model calls `o` lost, although `o^.deinit_with(f)`
ends it (`ed_optional_pointer_*`, #2501). Passed to a function, `o` is right (`ed_optional_passed`).
