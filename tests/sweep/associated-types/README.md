# Feature: the `comptime` members of a trait

A feature of the rule loop (#2057)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
trait that asks for a type, `comptime E: Copyable`, or for a value,
`comptime k: Int`, or gives one, and `T.E` and `T.k` in generic code. Its
two other parts are [trait-inheritance](../trait-inheritance/README.md) and
[generic-methods](../generic-methods/README.md). It builds on plain traits
([traits](../traits/README.md), #1333) and on constants and parameters
([comptime](../comptime/README.md), #1814).

In one sentence: a member of a trait has a type, as a parameter of a function
has; a struct gives it a value of that type; and generic code knows its type
and nothing else.

## Rule

### What a trait asks for

1. **A member and its type.** `comptime E: Copyable & Writable` asks for a
   type that conforms to both, an *associated type*. `comptime k: Int` asks
   for a value. A bound may have a name of its own (`at_bound_alias`). With
   `= v` the member has a default (`at_default`, `ct_typed_const_ctif`). A
   default of the wrong type is an error of the trait
   (`dv_type_default_bad`, `dv_val_default_bad`).
2. **`comptime x = v` without a type asks for the type of `v`**, with `v` as
   the default. This explains which of these a struct may change:
   - The type of `5`, `"a"` or `1.5` is a literal type that holds one value,
     and the type of `Int` as a value is "the type `Int`". So the member is
     fixed: a struct may repeat it, also in other words, but not change it
     (`at_const_override*`, `at_const_val_override*`, `ov_string`,
     `ov_float`, `ov_type_other_copy`, `dv_const_override_eq_expr`,
     `dv_const_override_type_alias`), and not give it the type `Int`
     (`dv_const_override_typed`).
   - `Self.k + 1`, `True` and `UInt8(3)` have the types `Int`, `Bool` and
     `UInt8`, so they are only defaults (`ov_int_expr`, `ov_bool`,
     `ov_uint8*`, `dv_const_override_dep`). For `comptime L = Self.E` it is
     the bound of `E`, so any type that meets it will do
     (`ov_type_alias_dep`); for `List[Self.E]` it is that list type
     (`ov_type_dep*`).
3. **Members may use each other** through `Self`, in any order
   (`dep_order`, `at_value_dep`, `at_req_uses_self_type`), and static methods
   too (`dep_default_uses_static*`). The bare name is rejected
   (`at_bare_in_trait*`). A cycle is an error, within the trait and once a
   struct closes it (`dep_cycle*`).
4. **A member may have parameters**: `comptime F[n: Int]: Int` asks for a
   family of values or of types, used as `T.F[2]` (`at_param_assoc*`).

### What a struct must give

5. **Every member, by its name**, as a `comptime` member: a field of the name
   does not count (`at_missing*`, `at_field_named`). Its value must fit the
   type of point 1: a type that meets the bound (`at_bound_unmet`,
   `at_value_for_type`), a value of exactly that type, where a literal
   converts (`ov_int_lit_conv`, `ov_int_float_conv`, `ov_string_req*`,
   `ov_int_from_uint8`). A declared type of the struct's own member must be
   at least as strong (`ov_assoc_typed*`, `ov_type_val_typed*`). Else
   `traitConformance`.
6. **In the struct the member is its value.** `Self.E`, `A.E` and `a.E` are
   `Int` when `E = Int` (`at_self_result`, `at_struct_name`,
   `at_value_name`), with no trace of the trait, and the methods are compared
   with the requirements after `Self.E` is put in (`at_result_other`,
   `at_req_param*`, `at_req_list`, `at_array_len`). It may come from a
   parameter of the struct (`at_from_param*`, `at_forward*`).
7. **Two traits that ask for a member of one name** get the same one, which
   must fit both (`at_same_member_two*`, `at_member_type_and_value`,
   `ov_struct_types`). See points 11 to 13.

### What generic code knows

8. **`T.E` is a type of its own**, of which only the bound is known, like a
   type parameter with that bound: what a value of it can do, how it is
   copied, moved and destroyed, and to what it can be passed
   (`at_print_unbound`, `at_implicit_copy`, `at_unknown_attr`, `at_as_int`,
   `at_abandon`, `at_move_unmovable`, `at_type_param_pass*`, `at_construct`,
   `at_static_of_assoc`, `at_eq_assoc`, `at_loud`). It goes on:
   `T.I.E`, and a trait may bound `E` by itself (`at_nested*`,
   `at_const_of_assoc`, `at_recursive_*`). `T.E` and `U.E` are different types
   (`at_two`). A claim can add to it, `where conforms_to(T.E, Writable)` and
   `comptime if` alike, but `where T.E == Int` does not make a `T.E` an `Int`
   (`at_print_where`, `at_print_ctif`, `at_where_eq*`,
   `at_conforms_assoc`), as for any parameter.
   Likewise `T.k` is an unknown value, the same as itself only
   (`ct_eq_*`, `wh_val*`).
9. **A member whose type fixes its value is known** in generic code: with
   `comptime E = Int`, a `T.E` is an `Int`, and with `comptime k = 3`,
   `Array[Int, T.k]` is `Array[Int, 3]` (`at_const_generic`,
   `at_const_default_gen_child`, `at_const_gen_array`, `ct_const_where`,
   `ct_opaque_self_*`, `dv_lit`, `dv_type_*`). A member of any other type is
   not, though it has a default: `comptime k: Int = 3` and
   `comptime j = Self.k + 1` are unknown values, and `T.j` is not `T.k + 1`
   (`at_const_default_gen`, `at_const_typed_gen`, `ct_default_*`,
   `ct_derived`, `dv_dep_*`, `dv_typed_const`, `dv_type_alias_direct`). One
   thing the known `T.E` does not do is to take part in a conversion from
   a literal or a constructor: `var a: T.E = 3` is rejected
   (`at_const`, `ct_opaque_gen_*`, `ct_opaque_self_var`,
   `ct_opaque_self_construct`, `ct_opaque_self_list*`).
10. **A call.** A parameter is inferred from an argument whose type it is,
    never from one of the type `T.E`, and the arguments are read from left to
    right: `g(x: T, y: T.E)` can be called without brackets, `g(y: T.E, x: T)`
    and `g(y: T.E)` cannot (`at_param*`, `at_field_infer`). Then `T.E` is the
    member of the struct (`at_param_conv`, `at_param_dep_*`), and so is it in
    the result (`at_basic`, `rt_*`) and in the fields of a generic struct
    (`in_struct_*`, `at_field_of_assoc`). In generic code `x.E` on a value
    is no type, though `type_of(x).E` is (`at_param_value_name`,
    `at_type_of`), and `K.E` on a trait never is (`at_trait_name`).

### One name in several traits

11. **Asked for twice.** When a parameter conforms to several traits that ask
    for `E`, by `P & Q` or because one inherits the other, `T.E` has the
    bounds of all (`at_two_order*`, `at_child_*`, `at_pick_*`). But what a
    method of `P` gives is an `E` as `P` declares it: `print(x.f())` needs
    `Writable` in the bound that the trait of `f` has. Assigning it to a
    variable of the type `T.E` gives it the others (`pv_*`,
    `at_child_narrows`, `at_same_member_two`).
12. **Two types for one member clash** (`duplicate`) as soon as one thing has
    both: a parent's `comptime k: Int` and a `comptime k = 5` do, since the
    types differ by point 2. Two bounds never do, nor equal values. A child
    that declares the member again is such a thing
    (`at_child_const_val`, `dv_const_child_*`, `dv_type_child_const*`,
    `ov_redecl_*`), and so are a trait that inherits both, a type parameter
    of a struct, `Some[P & Q]`, and a type parameter of a function that its
    signature, its body or a call names (`cl_trait*`, `cl_struct_param*`,
    `cl_some`, `cl_arg_type*`, `cl_named_in_body`, `cl_result_type`,
    `cl_called*`). A function that never names it is no error uncalled, and a
    struct that conforms to both and fits both is none
    (`cl_unnamed`, `cl_struct_same`, `cl_plain_use`,
    `ov_comp_types_unused`, `rf_comp_comptime_types`). The error comes after
    all others, even of later declarations; only where the member itself is
    named, `X.k`, does it stand there (`cl_after_*`, `cl_before_*`,
    `cl_member_used`, `cl_value_*`, `cl_method_*`).
13. **Defaults.** One default is enough for all the traits that ask, the
    child's for the parent and the reverse (`at_child_default_*`,
    `at_child_req_parent_default`, `at_one_req_one_default`,
    `at_diamond_default`). Two defaults, even equal ones, are
    `traitConformance` in a struct that gives no value of its own
    (`at_two_defaults*`, `at_two_consts`). It is reported in the order of the
    declarations, among the bodies (`tv_*`, `tm_after_body`).

### Which error is first

14. The pairs of errors are in
    [trait-inheritance](../trait-inheritance/README.md#which-error-is-first).

## Left out: two likely compiler bugs

A default is not checked against the other traits that ask for the member. A
struct that takes `comptime E: AnyType = M` from one trait is accepted
although another asks for `E: Copyable`, and generic code that relies on it
then fails with an internal message. By point 5 this is `traitConformance`,
which is what a member of the struct's own gets, and a method that it leaves
unmet (`us_type_method`). Modular knows it (`modular/modular#7486`):
[the record](../../../docs/conformance/compiler-bugs/issue-2057.json).

When a child declares `E` again with a weaker bound, or the default for `E`
comes from a trait with another bound, a struct's `f(self, x: Int)` no longer
meets `f(self, x: Self.E)`, though its `E` is `Int`:
[the record](../../../docs/conformance/compiler-bugs/issue-2057-bound-loses-value.json).
The nearest programs that work are recorded (`wb_*`).

## Probes

- `at_*`: associated types, with a trait `N` that asks for `E` and for
  `get(self) -> Self.E`. `ov_*`: what a struct may give. `dv_*`, `ct_*`: what
  is known of a member with a value. `pv_*`: point 11.
- `dep_*`: members that use others. `wh_*`: in a `where`. `in_*`, `rt_*`: in
  the fields of a struct and in results. `it_*`: the library's `Iterator`,
  whose `Element` is such a member. `fn_*`: a member that is a function.
- `us_*`: defaults that meet another trait's requirement or not.
- `cl_*`: two types for one member. `tv_*`, `tm_*`: when two defaults are
  reported. `wb_*`: two bounds for one member.
