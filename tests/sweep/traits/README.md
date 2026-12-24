# Feature: traits and trait-bound generic functions

A feature of the rule loop (#1333)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
the last of the breadth epic #1329. The human ruled on 2026-12-13 that gate
GM includes trait declarations, structs that conform to them or fail to,
and generic functions whose type parameters have trait bounds, called at
concrete types, with no `comptime` evaluation. The rulings of 2026-12-16 on
#1333 class an explicit type argument that fails its bound as
`typeMismatch`, a transfer without `Movable` as `notMovable` and an owned
value left without `Deinitable` as `missingExplicitDestruction`.

It combines with the type names of the error-classes feature
([error-classes](../error-classes/README.md#trait-cases), #1596), whose
`kind_trait_*` and `kind_copyable_*` probes put a trait where a type is
expected, and with the settled rules of a call: the order of its operands
([operand-order](../operand-order/README.md)), when its values die
([destruction](../destruction/README.md)) and raising
([raising](../raising/README.md)).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The first hypothesis checked a generic body at
each concrete type that a call gives it, as the scope ruling words it. The
probes showed that the compiler checks the body once, against its bounds
alone, before and without any call, and that the concrete type matters
only at the call and when the body runs.

1. **A trait.** `trait K:` declares requirements: methods whose first
   parameter is `self` (`a_required_no_self` is `invalidSelf`), or
   `@staticmethod` methods (`a_static`). A static method takes no
   receiver: `S.m(…)` calls it (`r_static_constructs`), with a function's
   argument count (`g_static_arity`), and a parameter named `self` is an
   ordinary one there (`a_static_self_param`). `x.m(…)` through a value
   evaluates `x` and calls the method without it
   (`r_static_through_value`, `r_static_through_variable`). A static
   default is inherited (`a_static_default`). A body of `...` makes a method
   required; any other body is the method's default (`a_default_used`,
   `a_required_body_pass`). `trait L(K):` inherits `K`'s requirements,
   and a trait may inherit several, the prelude's among them
   (`a_inherit*`). A trait holds no `var` (`a_var_field`, `invalidType`).
   Its name is a declaration of the file, like a struct's or a function's,
   so two of one name are `duplicate` in either order (`a_duplicate_trait`,
   `a_trait_then_fn`, `a_fn_then_trait`, `a_struct_then_trait`,
   `a_trait_then_struct`). It may stand after its uses
   (`a_trait_after_struct`, `a_trait_after_use`). The names in a
   requirement's signature resolve as in any signature
   (`a_required_unknown_type`, `a_required_unknown_result`).

2. **Conforming.** A struct conforms to the traits it lists, `struct
   S(K, L)`, and to every trait those inherit. A listed name that is a
   struct is `traitConformance`, an unknown one `unknownVariable`
   (`a_conformance_to_struct`, `a_conformance_unknown`), and a trait
   listed twice counts once (`a_conformance_twice`). For each requirement
   the struct has a method of its name that *fits* it, or the trait's
   default; otherwise the struct is `traitConformance`
   (`c_missing`, `c_misspelt`, `a_inherit_missing_*`,
   `a_two_traits_one_missing`). One method can meet the same requirement
   of two traits (`a_two_traits_same_method`). A method fits a requirement
   when:
   - both are static, or neither is (`c_static`,
     `c_req_static_impl_method`, `c_req_static_impl_static`);
   - after `self` they have as many parameters, of the same types in
     order, where `Self` in the requirement is the struct (`c_param_bool`,
     `c_param_fewer`, `c_param_extra`, `c_req_self_param_impl_int`); a
     default value does not make an extra parameter optional
     (`c_param_extra_default`), and the names do not matter
     (`c_param_renamed`);
   - each parameter, `self` included, has the requirement's convention,
     or `read` where the requirement's is `mut` or `var`: a method that
     only reads its argument can stand in for one that changes or owns it,
     never the reverse (`c_req_mut_impl_read`, `c_req_mutarg_impl_read`,
     `c_req_var_impl_read`, `c_req_varself_impl_read` fit; `c_param_var`,
     `c_param_mut`, `c_self_mut`, `c_self_var`, `c_req_var_impl_mut`,
     `c_req_mut_impl_var`, `c_req_mutself_impl_var` do not);
   - its result is the requirement's, `Self` being the struct
     (`c_result_bool`, `c_result_none`, `c_req_self_result_*`);
   - it raises only if the requirement does (`c_raises` does not fit,
     `c_req_raises_impl_not` does).

   Among the overloads of the name, one that fits is enough
   (`c_overloaded_one_matches`, `c_overloaded_none_matches`).

3. **Defaults.** A default body is checked once, for every struct, with
   a `self` that has only the requirements of its trait and of the traits
   it inherits (`a_default_unknown_attr` reports that `_Self` has no
   attribute `n`). It runs on each conforming struct that does not
   declare the method, and calls that struct's methods
   (`a_default_calls_required`, `a_default_calls_default`,
   `a_inherit_default_uses_parent`, `a_default_mut_self`). A struct's own
   method replaces the default (`a_default_overridden`, `r_dispatch`).

4. **A generic function.** `def g[T: B, U: C](x: T, y: U)` has type
   parameters, each with a bound: a trait, a composition `K & L` of
   traits, or `AnyType`, which allows nothing. A bound that names a
   struct, `Int` or a function is `valueAsType`, an unknown name
   `unknownVariable` (`g_struct_bound`, `g_bound_is_prelude_struct`,
   `g_fn_bound`, `g_unknown_bound`). A parameter may share a struct's
   name, and hides it in the function (`g_bound_shadows_struct`,
   `g_param_is_struct_name`). A method may have type parameters too
   (`g_method`).

5. **The body knows only the bound.** The body is checked once, in the
   order of the declarations, whether anything calls it or not
   (`g_unused_body_error`, `o_generic_error_then_fn_error`), with each
   type parameter a type that has exactly what its bound gives, and
   nothing of the types that calls will give it:
   - its methods are the requirements of the bound's traits and of the
     traits they inherit; any other member is `unknownAttribute`
     (`b_attr_not_in_bound`, `b_method_not_in_bound`), and a call of one
     follows the rules of any call (`b_struct_has_unbound_field_via_trait`
     is `arityMismatch`). An operator needs its method in the bound
     (`b_add_without_method`, `b_eq_without_equatable`: `missingMethod`),
     `print` needs `Writable` (`b_print_without_writable`, `notPrintable`),
     `.copy()` needs `Copyable` (`b_copy_without_copyable`,
     `notCopyable`), and `T()` an initializer that the bound requires
     (`b_construct`, `noMatchingInit`);
   - it is copied implicitly only under `ImplicitlyCopyable`
     (`b_implicit_copy`, `b_return_param`, and `b_implicit_copy_copyable`
     with `Copyable` alone, are `implicitCopy`), and moved, `x^`, only
     under `Movable`, else `notMovable`, which the type phase reports
     (`b_transfer_not_movable`, `b_transfer_user_trait`,
     `b_mv_return_unmovable`, `o_not_movable_then_fn_error`); `Copyable`
     and `ImplicitlyCopyable` inherit `Movable`
     (`b_mv_copyable_moves`, `b_mv_implicitly_copyable_moves`);
   - a value of it that the body owns, a `var` parameter or a local, may
     reach the point where it would be destroyed only under `Deinitable`;
     otherwise it is `missingExplicitDestruction`, which the flow phase
     reports (`b_owned_abandoned*`, `b_local_abandoned`,
     `g_local_of_param_type`, `b_implicit_copy_bound`,
     `o_abandoned_then_fn_error`, `o_abandoned_then_flow_error`).
     `Movable` alone does not allow it (`b_owned_movable_only`), nor does
     `ImplicitlyCopyable` (`b_mv_implicit_copy_not_deinit`); `Deinitable`
     does (`b_mv_deinitable_owned`), and a value moved into another owner
     hands the obligation on (`b_owned_moved_out`, `b_transfer_movable`,
     `b_mv_chain_moves`, `b_mv_both_branches_move`, `b_mv_branch_moves_on`).
     Such a point is the end of the variable's scope or of the function
     (`b_mv_owned_unused`), an assignment that replaces the whole value
     (`b_mv_overwrite`), the join after an `if` one branch of which moved
     it out (`b_mv_one_branch_moves`, after the branch's own local), and
     the end of a call's result that nothing takes, named
     `(expression temporary)`: an expression statement, `_ = e`, or an
     argument of `print` (`b_mv_statement_temporary`,
     `b_mv_discard_temporary`, `b_mv_print_temporary`), but not one passed
     on as a `var` argument (`b_mv_nested_temporaries`). A local declared
     without a value holds nothing (`b_mv_declared_unset`);
   - it is no concrete type: an argument of it does not convert to a
     struct (`b_pass_to_concrete`, `typeMismatch`), and it meets the bound
     of a generic it calls only when its own bound is that bound or
     inherits it (`g_nested`, `g_nested_child_bound` fit;
     `g_nested_parent_bound`, `g_nested_unrelated_bound` are
     `typeMismatch`);
   - parameters keep their conventions: a `read` one cannot be assigned or
     have a `mut` method called on it (`b_assign_param`,
     `b_mut_method_on_read`: `immutablePlace`).

6. **A call.** Each type argument is given, `g[S](x)`, or inferred from
   the argument whose type it is (`g_explicit`, `g_inferred`). One that
   no argument gives and the call does not name is `arityMismatch`
   (`g_cannot_infer`), as are an extra type argument and an extra or a
   missing value argument (`g_too_many_params`, `g_too_many_args`,
   `g_too_few_args`). A parameter inferred from two arguments takes the
   first one's type, and the second must have it (`g_same_param_two_types`,
   `g_two_params_swapped`: `typeMismatch`). The type must meet the bound:
   a struct meets a trait it declares or inherits through a trait it
   declares (`g_child_struct_parent_bound`), not one whose methods it
   only happens to have (`g_unmet_inferred`); `Int`, `Bool` and literals
   meet only prelude traits (`g_writable_int`, `g_equatable_int`,
   `g_comparable_int`; `g_user_trait_on_int`, `g_unmet_*`). Not meeting
   it is `typeMismatch`, inferred or explicit (`g_unmet_explicit*`,
   `g_writable_struct*`, `g_composition_half`), as is a trait or a value
   given as a type argument (`g_explicit_trait_arg`,
   `g_explicit_value_for_type`) or an argument of another type than the
   one given (`g_explicit_arg_mismatch`). A non-generic overload that
   fits wins over a generic one (`g_overload_concrete_and_generic`). The
   result has the concrete type, so `print(dup(3))` prints an `Int` even
   when `dup`'s bound lacks `Writable` (`b_copy_int_unbounded_result`).

7. **Running.** A call runs the body with each type parameter the
   concrete type: a method of the bound runs the concrete struct's
   method, or the trait's default (`r_dispatch`,
   `r_default_through_generic`, `b_static_through_param`). The order of
   operands, destruction and raising are those of a concrete function
   (`r_print_order`, `r_destroy_after_generic`, `r_destroy_temporary`,
   `r_owned_deinitable_destroyed`, `r_generic_raises`,
   `r_generic_raises_uncaught`).

8. **A trait where a type is expected.** A trait names no type of a value
   that a program can make: `def g(x: K)` is accepted, but no struct
   converts to it (`g_trait_as_type`, `typeMismatch`;
   `g_trait_as_type_uncalled` is accepted), and `K.f(x)` is
   `unknownAttribute` (`g_trait_as_type_method`). The error-classes
   probes give the rest of this rule, in every place a type can stand
   ([trait cases](../error-classes/README.md#trait-cases)).

9. **Where the errors come.** A default body is checked with the members
   of the structs, after the body of every free function, in the order
   of the declarations of structs and traits
   (`o_default_error_then_main_error`, `o_main_error_then_default_error`,
   `o_default_error_then_method_error`, `o_method_error_then_default_error`,
   `o_default_error_then_generic_error`). A struct that does not conform
   is reported once the type phase has checked every body, and before
   the flow phase (`o_missing_then_fn_error`, `o_missing_then_method_error`,
   `o_missing_then_default_error`, `c_missing_and_body_error`,
   `c_missing_then_main_error`, `o_missing_then_main_mismatch`,
   `o_missing_then_implicit_copy`, `o_missing_then_flow_error`,
   `o_missing_then_generic_abandoned`), the first such struct in the order
   of the declarations (`o_two_missing`, `c_two_structs_second_missing`).
   A field of an unknown type is a resolution error, first as always
   (`c_missing_then_bad_field`).

Points 10 to 13, on `Sized`, `Some[K]` and more calls, are in
[CALLS.md](CALLS.md).

## Out of scope

`comptime` parameters, [associated types](../associated-types/README.md) and
generic structs
([generic-structs](../generic-structs/README.md)). A trait's `var` is probed
only as the rejection it is.

## Probes

Every probe that declares one uses `trait K` with the requirement
`def f(self) -> Int`, a struct `S(K)` whose `f` returns its field `n`, and
`def g[T: K](x: T) -> Int: return x.f()`; the name says what changes.

- `a_*`: declaring traits, their requirements and defaults, inheritance,
  and their names beside other declarations.
- `c_*`: a struct's method against a requirement
  `def f(self, y: Int) -> Int` (`c_req_*` change the requirement too).
  `c_field_named_like`, a field named like the requirement, crashes the
  compiler (exit -11 at every level), so it is not recorded; the human
  ruled it a draft only, kept in
  [its record](../../../docs/conformance/compiler-bugs/issue-1333.json).
- `g_*`: generic functions and their calls: bounds, inference, explicit
  type arguments, arity, compositions and generics calling generics.
- `b_*`: what a generic body may do with a value of its type parameter.
- `r_*`: what valid programs print.
- `o_*`: which error comes first when a trait's error meets another.
- `sz_*`, `sg_*`, `sm_*` and `gl_*`: points 10 to 13, in
  [CALLS.md](CALLS.md) (#1814).

## Default values

The `d_default_*` probes cover the default values of parameters, which a
trait's requirement meets only with the same parameters
(`c_param_extra_default` is `traitConformance`). A call may leave out
the arguments from the first parameter that has a default, in a
function, a method, a static method, an initializer and a generic
function (`d_default_fn`, `_method`, `_static`, `_init`, `_generic`,
`_bool`, `_negative`, `_var`); leaving out one without a default, or
passing too many, is `arityMismatch` (`d_default_missing_required`,
`d_default_too_many`). Mojo evaluates a default value once, when it
compiles the program: a call there runs no code at run time
(`d_default_evaluated_once`). A call through a type parameter takes the
default of the trait, not the struct's (`d_default_trait_and_struct`),
and none when the trait declares none, even if the struct does
(`d_default_struct_only_generic` is `arityMismatch`), while a direct call
takes the struct's (`d_default_struct_only`).

## Printing a struct

The `w_*` probes (recorded 2026-12-20) settle how `print` writes a
struct that conforms to `Writable`:

1. `print(a, b, sep=" ", end="\n")` writes each argument's text into one
   line, `sep` between them and `end` after; the line comes out only once
   every argument is written, so a `print` inside a `write_to` comes
   first (`w_side_effect`, `w_print_sep`, `w_print_end`).
2. An argument of `print`, and of `w.write`, must declare `Writable`:
   else `notPrintable`, even when the struct has a `write_to`
   (`w_no_conformance`, `w_wrong_write_arg`).
3. A struct's text is what its `write_to(self, mut w: Some[Writer])`
   writes: each `w.write(x, ...)` appends the texts of its arguments with
   nothing between them (`w_direct_print`, `w_two_writes`, `w_nested`);
   writing nothing gives the empty text (`w_empty_write`). `w` must be
   `mut` (`w_read_writer` is `immutablePlace`); `[W: Writer](mut w: W)`
   fits too (`w_generic_writer`).
4. Without a fitting `write_to`, `Writable` gives one: `S(a=1, b=True,
   s=x, i=In(n=2))`, the fields in order, a string unquoted, a struct by
   its own text (`w_default_*`, `w_missing_write_to`). A raising
   `write_to` does not fit, and the default is used without an error
   (`w_raising_write`).
5. A temporary printed is destroyed after its line (`w_deinit_order`);
   `write_to` called directly appends to a `String` (`w_call_directly`).

## Disagreements with the model

This folder's own `behind.json` lists every probe of it that the model
gets wrong: 8 of the 318 recorded probes, each under the issue that
covers it. The model reads
trait declarations, gives a struct its traits' defaults, checks a
struct's conformance (rule points 1 to 3 and the conformance step of
point 9), and models generic functions (points 4 to 8): each type
parameter stands in its function for an archetype, a type of its own with
only what its bounds promise, so the body is checked once, called or not;
a call runs the instance at its type arguments, written or inferred, and
an instance's body is not checked again. A struct's method may take type
parameters too, and `K.f(x)` through a trait's name is `unknownAttribute`.
A struct's or a trait's method may be static, called through the struct
or a type parameter; a static requirement is met by a static method only.
A `Writer` parameter is a `String` (the subset's only `Writer`), and
`print` writes a `Writable` struct with its own `write_to` or the
default (points 2 to 5 of "Printing a struct"). Left behind are:

- two found by generated programs (#1793), under #1600: a default calls
  `Self.st(3)` (`a_default_self_static`), and `self: K` in a requirement is
  `invalidSelf` (`a_self_typed_trait`);
- a range as the argument of a type parameter (`sz_bound_range`), under #1814;
- the static method called through a value (`r_static_through_*`),
  under #781;
- the default values the subset leaves out: a call or a string literal
  (`d_default_evaluated_once`, `d_default_string`) and a trait's
  (`d_default_trait_and_struct`), under #1689.

`c_statement_before_ellipsis.mojo.held` is held: a statement before the
`...` of a trait's method makes a body that lacks its `return`
(`missingReturn`), and the model drops the statement, so the suite's
round trip fails (#1600).

## Diagnostics

Seven messages had no class; `tests/conformance/diagnostics.json` now
classes them:

| Message | Class |
|---|---|
| `invalid call to 'g': 'g' parameter 'T' has 'K' type, but value has type '…'` | `typeMismatch` (ruled 2026-12-16) |
| `invalid call to 'g': unexpected parameter` | `arityMismatch` (ruled on #932) |
| `invalid call to 'g': failed to infer parameter 'T'` | `arityMismatch` |
| `invalid call to '__init__': no candidates found` | `noMatchingInit` |
| `cannot define a struct here with name 'K'` | `duplicate` |
| `traits do not support 'var' fields; …` | `invalidType` |
| `Direct access of trait members is not supported.` | `unknownAttribute` |

The last five follow the nearest class of the same kind of error: a
missing type argument as a missing argument, an initializer that no
candidate fits, a second declaration of a name, a member a trait cannot
hold, as a struct cannot hold a trait, and a member that cannot be read.
The new pattern for `__init__` also classes `error-classes/kind_trait_result`.

The two classes of the 2026-12-16 ruling are `CheckError` classes with
patterns of their own: `notMovable` ("cannot transfer value into
destination, because 'T' doesn't conform to 'Movable'") and
`missingExplicitDestruction` ("'x' abandoned without being explicitly
destroyed: unhandled explicitly destroyed type 'K'").
