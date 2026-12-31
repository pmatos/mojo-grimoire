# Feature: closures that change what they hold

The second part of [lambda-forms](../lambda-forms/README.md) (#2504): a closure whose
body changes a variable that it captures by `var`. [closures](../closures/README.md)
says what a closure holds, and when it is made, copied and destroyed.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **The body may change it** in every way that a local variable may be changed: by an
   assignment, `+=`, `:=`, an unpacking, a `mut` argument, a method, a field, an
   element, a `ref` name, a swap, or an inner closure that captures it by `mut`, `ref` or
   `var` (`ch_body_*`, `ch_by_ref`, `ch_swap`, `ch_inner_*`). A variable captured by
   `imm`, the default of a `lambda`, may not: `immutablePlace` (`ch_imm_default`,
   `ch_field_changed_imm`). `x^` with no new value is `uninitializedAtExit`
   (`ch_uninit_after_move`). The target of a `for`, or a parameter of the same name, is
   another variable (`ch_body_for_target`, `ch_plain_param_shadow`).
2. **The variable outside never changes** (`ch_int3`, `ch_outside`).
3. **Whether the change lasts to the next call** depends on where the closure is held.
   - **In registers**, when all that it holds is `RegisterPassable`. Then each call
     works on a copy, and every call starts from what was captured:
     `print(step(), step(), n)` prints `2 2 1` (`ch_int3`, `ch_deep_reg`).
     It is a copy of the bits: no copy initializer runs. A body that replaces a value that
     owns something destroys the captured one again in every call and once more at the
     end, and the new one never (`ch_reg_replace*`, `ch_reg_moved_out_and_back`).
     With an `ArcPointer` that frees memory still in use, so it is part of the
     compiler bug below.
   - **In memory**, otherwise. Then a change lasts, and the next call sees it: `ab abb abbb`
     (`ch_string_short`, `ch_plain_struct1`, `ch_counter_loop_mem`).
   It is one or the other for the whole closure: an `Int` beside a `String` keeps its
   changes too (`ch_int_string`, `ch_unused_var_string`).
4. **What is `RegisterPassable`** is decided by the declared types:
   - `Int`, `Bool`, floats, `SIMD`, `StaticString`, plain functions, `Span`, pointers, a
     struct declared `RegisterPassable` or `TrivialRegisterPassable`, one with a
     destructor included, and `Tuple`, `Optional` and `Variant` of these (`ch_bool`,
     `ch_simd`, `ch_reg_del`, `ch_tuple`, `ch_hold_*`);
   - a closure that is itself held in registers (`ch_nested_closure_reg`);
   - what is captured by reference (`imm`, `mut`, `ref`) counts by the type of the
     variable: a reference to an `Int` is in registers, one to a `String` or to a plain
     struct, `self` included, is not (`ch_imm_beside`, `ch_hold_ref_*`, `ch_ref_string`,
     `ch_ref_plain_struct`, `ch_mem_captured_by_reg_ref`, `ch_self_*`);
   - `String`, and so `var s = "a"`, a plain struct, even one of `Int`s, `List`, `Dict`,
     `Array` and the rest are not;
   - a type parameter counts by its bound, so `T: Copyable` is in memory
     for an `Int` too, and `T: RegisterPassable & …` is not
     (`ch_type_param_memory`, `ch_type_param_register`, `ch_hold_generic_*`).
     `conforms_to(T, RegisterPassable)` in a `where`, a `comptime if` or a
     `comptime assert` counts as a bound where it is known, and so does a trait that
     implies it (`ch_where_*`, `ch_assert_reg`, `ch_branch_*`, `ch_struct_where`).
     For a `var` capture that is where the closure stands, and for a reference where
     its variable was declared: a variable made before the `comptime if` is in memory for
     an `imm` in the branch (`ch_branch_outer_*`, `ch_branch_imm_argument`,
     `ch_assert_after_*`, `ch_branch_inner_imm`). A closure made before keeps its kind
     (`ch_branch_before`, `ch_branch_outer_closure`);
   - a struct that is `RegisterPassable where …` when its claim holds
     (`ch_cond_struct_*`). A struct that is only made of such fields is in memory, a
     wrapper around a closure in registers too (`ch_wrapper_captured`).

   It is decided once for each closure in the text of the program, where the declaration around it is checked. Another
   closure of the same name and body is another one, in another function, overload, method or `lambda`, and a copy of
   the declaration changes nothing (`ch_kind_*`). A default method of a trait is checked for a type of which only the trait is
   known, so its `self` counts by the bounds of the trait (`ch_kind_trait_default*`).
5. **A closure in memory is a value with changing fields.** `f.s` reads what the last
   call left (`ch_in_field`, `ch_field_outside`). Passing it `read` or `mut`, a loop over a
   list of them, an element, or a capture by `imm`, `mut` or `ref` uses the same one
   (`ch_pass_string`, `ch_in_list`, `ch_captured_*`, `ch_mem_returned_from_iter`). A copy,
   by `var g = f`, a `var` parameter, a field, a list literal or `{var f}`, takes the present
   state and is apart from then on (`ch_copy_changed`, `ch_mem_var_copy_param`,
   `ch_deep_mem`). It destroys what it holds at the end, once.
   - The arguments of a call may be fields of the closure, `f(f.q)`. In memory such an argument
     sees the change (`ch_arg_of_itself*`).
   - `f.n` of a `mut n` is a reference with no value to read or print (`ch_f_field_mut`).
   - `f.n = 9` from outside changes a closure of either kind for good (`ch_field_outside_reg`).
6. **The call borrows the closure read**, also when it changes. So `app(f, f)` is
   accepted (`ch_pass_two_reg`), and what `mut` forbids is as ever:
   `argumentExclusivity` (`ch_excl`, `ch_pass_two_mut`,
   `ch_pass_captured_mut_and_self`).
7. A `lambda` and a closure with brackets do the same (`ch_generic_lambda_change`,
   `ch_generic_closure_reg`, `ch_lambda_*`).
8. **At compile time every change lasts**, for a closure in registers too: `comptime a = run()`
   gives 234 where `run()` gives 222 (`ch_ct_*`, `ch_comptime_use`). This is a likely
   compiler bug.

## A type that cannot be captured

A variable whose type is an associated type of a parameter, `K.E`, cannot be captured by
`var`, changed or not. The error has no class. By reference, or inside a `Tuple` or an
`Optional`, it can (`ch_assoc*`, `ch_closure_of_plain_branch`). This is a likely
compiler bug
([record](../../../docs/conformance/compiler-bugs/issue-2504-associated-type-capture.json)).

## Left out: the optimizer loses changes

At `-O0` the compiler follows the rule in every program tried. At the default level it takes
the closure as unchanging, since the call borrows it read, and in some programs a change to one in
memory is lost or freed memory is read. Such a program has no result
to record
([record](../../../docs/conformance/compiler-bugs/issue-937-changed-capture.json)). This
met types that print when they are destroyed, a call through a generic function
that is not inlined, `app(f, f)` with a `String`, a closure with brackets and a `String`, and 16 of
the random programs. Whether a change should last is for Modular to say; until
then the model does what the compiler does at `-O0`, as ruled on 2026-12-30. The probes here are those whose result is the same at both levels.

## Tested by prediction

`ch_rand_*` are random functions that make one to three closures over two to four
variables, change, call, copy, pass and list them, and print all. Their output was predicted
from rules 1 to 7 before they were recorded. Of 40 programs, 27 have one result at both
levels, and it is the predicted one. For the other 13, and three longer ones, the result at
`-O0` is the predicted one.

## Probes

`ch_ct_*` compile time, `ch_hold_*` what a closure holds beside an `Int`, `ch_mem_*`
closures in memory, `ch_where_*`, `ch_branch_*` and `ch_assert_*` what is known of a type
parameter, `ch_two_errors_*` the order of errors, `ch_body_*` ways to change, `ch_inner_*` and `ch_captured_*` closures in
closures, `ch_pass_*` arguments, `ch_order_*` the order of errors.

## Status

The model follows the rule. `behind.json` lists what it still gets wrong:

- `ch_assoc*`, `ch_closure_of_plain_branch`: the model accepts what the compiler rejects. The human ruled on
  2026-12-30 that this is a compiler bug and that the model accepts it; the bug has no entry in the decision log yet.
- `ch_hold_span`, `ch_hold_pointer`: a closure would have to keep alive what a view that it holds leads to. The model
  marks such a program as outside the subset, and has only the `StringSpan`.
- `ch_mem_map`, `ch_reg_map`, `ch_iter_map_mem`: `map` over a closure that holds a variable is
  `noMatchingInit`, also when the closure changes nothing.
- `ch_in_field`: another class for a type parameter of a struct that two traits bound.
