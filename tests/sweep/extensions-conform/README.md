# Extensions: conformances

The third part of the feature of [extensions](../extensions/README.md)
(#2503): `__extension P(T, U):`.

## Rule

1. **The list** takes traits and compositions of them, none, the same one twice
   and one that the struct has already (`c_two_traits`, `c_composed`,
   `c_empty_parens`, `c_same_trait_*`, `c_struct_and_ext`). A child trait gives
   its parents (`c_child_trait`). A struct is an error, and so are `where`,
   `not` and a message (`c_struct_as_trait`, `lt_not_entry`,
   `lt_paren_message`). `RegisterPassable` traits are not possible
   (`lt_trp_struct`).
2. **What it needs.** Each requirement of the trait must be met by exactly one
   method with its signature, of the struct or of *this* extension
   (`c_req_in_struct`, `rq_split`).
   - One of another extension does not count, and neither does one of this
     extension for the struct's own traits (`c_req_in_other_ext`,
     `q_child_other_ext_gives`, `c_struct_req_in_ext`).
   - *The trait's defaults are not taken*: a method or a constant that has one
     must be written too (`c_default`, `rq_default_other*`,
     `rq_const_default`). A default that the struct has from a trait of its own
     counts (`c_two_defaults`, `rq_default_from_struct`). So
     `__extension P(Writable)` needs `write_repr_to` as well (`c_writable`,
     `lt_writable_full`).
   - A `comptime` requirement must be a constant of the struct, not of the
     extension and not a parameter (`c_assoc_const*`, `rq_const_in_ext*`,
     `q_type_as_param`). A method whose type names such a requirement never
     meets it, whoever gives it (`rq_type_in_*`, `q_type_method_dep_concrete`,
     `q_const_value_dep`).
   - The same signature in the struct and the extension, or in two extensions
     that both list the trait, is an error, used or not
     (`rq_both_same_sig*`, `rq_two_exts_same*`). An extension without the trait
     does not disturb (`rq_two_exts_one_plain*`), nor do other overloads
     (`rq_overload_*`).
   - A method whose first parameter has another name and the struct's type
     meets a requirement that takes `self` (`q2_no_self_req`).
   - The names of parameters and `self` against `mut self` are compared as for
     a struct (`rq_param_name_differs`, `q_req_mut`).
   - What the language makes for a struct with a trait stays: a struct that is
     `Writable` prints as before when an extension without the trait declares a
     `write_to`, and only a call of `write_to` is ambiguous (`dv_*`,
     `c_writable_struct_method`).
   - An extension that stands in the file of neither the struct nor the trait
     gives nothing. The struct still needs each method of the trait itself, or it
     is rejected (`ov_*`).
   - `Equatable` without its methods is an error only where `==` is used
     (`c_equatable_default`), and `Copyable` with a field that cannot be copied
     only where the value is copied (`ct_copyable_field`).
   - A struct with a `where` cannot be given a trait that needs a method
     (`hw_conform` in `extensions`).
   - What is missing is `traitConformance` at the line of the struct. Of
     several traits in one list the first by name is reported, and of several
     extensions the first in the text (`o3_miss_*` in `extensions-order`).
3. **Where it holds.** A body sees the conformance when three things are true.
   - It sees the extension, by the rule of
     [extensions-files](../extensions-files/README.md).
   - The extension stands in the file of the struct or of the trait, or one of
     these two files imports it with a star (`or_trait_in_main`,
     `or_struct_in_main`, `or_trait_file_star_b`, `or_struct_file_star_b`). A
     `from` import there does not count, nor does the same package
     (`or_struct_file_from_b`, `or_same_package*`). Elsewhere the type does not
     conform. If the *extension* holds the required method there, the program
     is rejected at the struct, even unused (`or_both_in_a`,
     `or_req_in_ext_unused`); if the struct holds it, it is not
     (`or_req_in_struct_unused`).
   - *The heads of the extensions were checked before.* That happens when the
     first extension of the `main` file has its turn, whatever struct that one
     extends, or when something first looks up a member of the
     struct in a body that sees it. Without one of these the conformance is not
     there, `typeMismatch` (`k1_after_main_*` in one file, `k2_*`, `k3_*`).
     - In the `main` file any extension above the use is enough, since all of
       the file are checked with it
       ([extensions-order](../extensions-order/README.md#rule)): the one that
       gives the conformance may stand below (`k1_before_main_*`,
       `h_other_ext_above*`, `l_conform_other_ext_above` in
       `extensions-order`). It does not check imported ones
       (`i_main_ext_turn_imported`, `v2_main_star_ext_turn`,
       `w9_main_turn_star_b`).
     - An imported extension has its turn after the whole `main` file, in the
       passes of [modules-order](../modules-order/README.md), one at a time
       (`w9_a_turn_*`), so the body
       itself must look up a member (`k2_make`, `k2_field_before`,
       `k4_a_read_first`, `k4_a_read_second`, `k4_a_ext_after*`).
     - In the `main` file a struct whose initializer or copy is made by the
       language looks up the types of its fields at its own turn (`kh_*`).
     - Lookups are: a field, a method, a constant, `P(...)`, an operator,
       `var q = p^`, a literal that becomes an `Int` (`k2_field_before`,
       `k2_method_before`, `k5_static_const`, `k2_P_init_before`,
       `k5_equality`, `k2_move_before`, `k3_int_var_arg`), a condition, `with`,
       a subscript, `p()`, an implicit conversion to `P`, a case of an enum
       and a `match` of it (`h_*`), `in` and an in-place operator
       (`kh_contains`, `kh_iadd`), in the order in which
       the expressions are checked, also in code that never runs
       (`k5_same_expression*`, `k5_in_dead_branch`). `P(...)` and `P.f()` count
       also where the struct leaves parameters open (`gt_make_generic_*`,
       `gt_static_*`).
     - A type that names a member is a lookup: `P.E` or `P[Int].U` in the
       signature of a function, and `Self.E` or `Self.U` in a field or in the
       signature of an initializer, at the turn of the struct. So a generic
       struct with a field `Self.U` has what its extensions give in all bodies
       below it (`gs_*`, `gt_*`, `gp_*`). In a method the signature, the `where`
       and the body come too late, as do constants (`gt_method_*`,
       `gt_where_self`, `gt_const_self*`).
     - They are not: naming the
       type, a parameter or a list of it, `len`, a member of another struct
       (`h_len`, `h_list_of`, `j_other_*`), `ref`, an implicit copy, passing
       `p^`, `print`, `_ =` and `conforms_to` (`k2_P_named`,
       `k2_show_sig_before`, `k5_ref`, `k5_implicit_copy`, `k5_var_param`,
       `k5_list_*`, `k5_print`, `k5_deinit`, `k2_conforms_*`).
     - What another file's signature looked up counts, its bodies come too
       late (`x2_head_checked_in_other_file_*`).
4. **What it gives.** A bound `A: T` accepts the struct, the call runs the
   method of the extension, and the trait's operators and `print` work in a
   generic function (`c_basic`, `c_forwarded`, `q_eq_generic`,
   `q_print_struct_writable_ext_used_generic`).
   - A copy without `copy()` needs `ImplicitlyCopyable` as a bound does: the body
     must see the extension, and its head must have been checked before (`im_*`,
     `dn_*`). So does a key of a dictionary or an element of a set (`ky_*`).
   - *What holds a value does not have the trait*: a list, an array, a tuple, an
     `Optional`, a deque or a dictionary of `P` cannot be printed or compared,
     while a field `P` of a struct with a made `==` or `print` can (`hd_*`).
   - `conforms_to(P, T)` is still false for the known type, and so is a `where`
     on it and a conditional conformance such as that of `List[P]`
     (`c_conforms_to_*`, `ct_cond_conformance`, `q_list_of_ext_writable`,
     `x_equatable_in`, `lt_copyable_list`).
   - *A call through a trait* runs the method that meets the requirement, with
     the names and the defaults of the trait's method, whatever other overloads
     the struct has, also in a compile-time value (`constant_calls.cases.json`). So a parameter of the type `Self` may be given by its name,
     also when its type makes the signature one that is known only for the struct
     (`ts_*`, `t_self_*`, `u_kw_self_two`). A direct call uses the struct's (`kw_*`, and `tn_*` in
     [defaults](../defaults/README.md)). When the traits ask for several methods
     of the name, the arguments tell which one is meant, as for the overloads of
     a struct: the best fit by number, name and type runs, and two that fit equally
     well are ambiguous (`bt_*`, `o_*`, `q_*`, `random_reqs_*`).
   - *A requirement is met* when exactly one method of the struct and of the extensions that
     give the trait fits it, whatever its types say of `Self` (`ge_*`), and a static
     `f(a: Self)` counts as an `f(self)` (`gd_*`). When the trait asks for several
     methods of the name, each has its own parameters after `*` (`rm_*`).
   - A conditional conformance in the head of the struct is met by its own
     methods alone, also where their conditions rule them out (`bt_cond_*`).
   - *A member type of a type parameter* stays what the trait says when only an
     extension gives the trait: `X.E` in a generic function is some type with the
     bounds of `E`, not the type that the struct chose, so an `Int` is no `X.E`
     (`at_*`, `at2_*`). When several traits in the bounds of `X` ask for `E`, the
     last of them by name decides, in whatever order they are written
     (`mb_*`, `mt_*`). `P.E` and `comptime A = P; A.E` are the chosen type. A
     constant `X.N` has its value, but `Array[Int, X.N]` is not `Array[Int, 5]`.
   - In the body of a generic function `conforms_to(A, T)` is decided when the
     function is instantiated, and is true there, for any extension that
     stands in the file of the struct or the trait (`c_conforms_to_generic`,
     `ct_generic_*`, `zc_conforms_to_*` in `extensions-files`).

`random_heads_*` are programs with uses and extensions in any order. A
predictor written from point 3 gives the first error of each of 78.
`moved_conf_*` are programs of the suite with one conformance moved into an
extension: of 87, 75 keep their result. In 11 of the others the trait has a
default, and in one the struct needs the moved method for another trait.

## Status

All probes are recorded and explained; see
[extensions](../extensions/README.md#status). The model disagrees on eleven (#2501):

- `lt_movable_full`: the model finds the call ambiguous before it finds that
  the struct cannot be moved. Three attempts at the order of the two failed.
  See #2564.
- `at2_param_default`: a default value of the type `X.E`, where only an extension
  gives the trait with `E`.
- `q2_variadic_pack` and `l_pack_trait`: an element of a pack of several types as
  a value.
- `bt_static_and_value_rev_*` and `bt_two_defaults_left_out_*`: a type parameter with
  two traits that both ask for a method `f`.
- `q2_where_assert_in_generic`: `downcast` of `std.builtin.rebind`.
- `bt_two_defaults_left_out_*`, `rm_02` and three of `random_reqs_*`: two requirements of one name,
  some with a member type `Self.E` that two traits ask for. See
  [trait-inheritance](../trait-inheritance/README.md#status).
