# Feature: traits that build on traits

A part of the feature of [the members of a
trait](../associated-types/README.md) (#2057): a trait that inherits others,
`trait Q(P)`, several traits as one bound, `P & Q`, and the default methods
that a struct gets from them. The rule of a trait on its own, and of what fits
a requirement, is in [traits](../traits/README.md) (#1333).

## Rule

### Inheriting and combining

1. **`trait Q(P, R)`** asks for all that `P` and `R` ask for, and a `Q` is a
   `P` (`rf_grandparent`, `rf_static_two`). A combination or its name may
   stand in the list, of a trait and of a struct (`rf_inherit_comp`,
   `rf_inherit_alias`, `rf_comp_alias*`). Naming a trait twice, or by two
   ways, changes nothing (`rf_inherit_twice`, `rf_comp_twice`, `rf_diamond`).
2. **`P & Q`** is met by a type that conforms to each, in any order
   (`rf_pass_comp*`). It combines traits only (`rf_comp_with_type`,
   `rf_comp_struct_list`: `missingMethod`).
3. **A trait inherits traits only**: a struct is `traitConformance`, a
   function `valueAsType`, and a cycle `recursiveStruct`
   (`rf_inherit_struct`, `rf_inherit_int`, `rf_inherit_fn`, `rf_cycle`,
   `rf_self_inherit`).

### The same method twice

4. **Asked for twice.** Methods that differ in their arguments are overloads
   (`rf_child_other_sig`). Two with the same arguments are one where their
   declarations say the same, also when just the receiver's convention or
   `raises` differ (`rf_two_traits_call`, `rf_two_traits_call_mut`,
   `rf_two_traits_call_raises`, `rf_child_redeclare_required`, `tw_raises`,
   `tw_one_parent`). Otherwise each call through the bound is
   `ambiguousCall`, whatever the struct has (`rf_two_traits_call_result`,
   `rf_child_other_result`, `tw_default`). To say the same,
   - results must be written alike, where `Self.E` is the member *of the trait
     that declares it*. The `Self.E` of two traits are two, though both are
     `Int`, and so are the parent's and one that the child declares again; two
     children share their parent's (`tw_known_result`, `tw_same_member*`,
     `tw_known_twice`, `tw_child_known`, `tw_child_again`, `tw_two_names`,
     `tw_child_result`);
   - a parameter whose member is known counts as what it is
     (`tw_known_param*`), one that is not as above (`tw_member_param`);
   - generic methods must have the same bounds and the same *names* of
     parameters (`tw_generic*`);
   - one more argument with a default value is a difference
     (`tw_extra_default`).
5. **One default is enough.** A child's default meets its parent's
   requirement, and a child that asks again with `...` keeps the parent's
   default (`rf_child_default`, `rf_diamond_override`,
   `rf_child_redeclare_required`, `df_child_default_assoc*`).
6. **Two defaults for one method** are `traitConformance` in a struct that has
   no method of its own there, whether the traits are unrelated or parent and
   child (`rf_two_defaults`, `rf_child_two_defaults`,
   `df_writable_default`, `tw_defaults_known`), and no error without such a struct
   (`rf_child_two_defaults_unused`, `rf_two_defaults_own`).
7. **A default is one more overload of the struct**, unless a method of the
   struct meets the requirement, where `Self` is the struct (`df_self_*`,
   `tw_self_written`). So it stands beside methods with other
   arguments (`df_overloads`, `df_overload_hides`, `rf_default_other_args`),
   and two of which only the result differs make a call ambiguous
   (`rf_default_other_sig`).

### The body of a default

8. **`self` is a value of an unknown type with the bound `P`**, the trait
   itself, by the rule of a generic function: it is copied, moved, ended,
   constructed and passed on as such a value (`df_copy*`,
   `df_implicit_copy*`, `df_var_self*`, `df_loud_self`, `df_construct*`,
   `df_pass_self*`, `df_other_self`, `df_operator`, `df_list_self`, `ls_*`),
   and has no field (`df_field`). What the trait inherits is there too
   (`df_len`, `df_str`, `df_eq_default`), and a claim adds to it
   (`df_ctif_self`, `df_ctif_const`).
9. **It runs as a method of the struct**: what it calls is the struct's own
   method where there is one (`df_calls_static*`, `df_static_via_self`,
   `df_mut`, `df_overloads`, `df_generic_struct`).
10. **An initializer is a requirement** as any method: `Self(3)` and `T(3)`
    work when the trait asks for `__init__(out self, n: Int)`, which
    `@fieldwise_init` meets, and a trait may give one (`df_construct_arg`,
    `df_construct_fieldwise`, `df_construct_missing`, `df_init_default`).
    A method that ends its receiver, `deinit self`, is one too
    (`df_deinit_self*`).

### Which error is first

11. The probes `er_A_B` hold two errors, `A` above `B`. They are reported in
    these phases, and within one in the order of the text:
    1. the head of a trait, and two defaults of one `comptime` member
       (`twodefct`), in turn with each free function, its body included
       (`fn`);
    2. the members of traits and structs: an unknown name in a bound
       (`unkbound`), a default of the wrong type, the body of a default
       (`body`), two defaults of one method (`twodef`);
    3. a member or a method that is missing or does not fit (`conf`, `bound`);
    4. a `comptime` member declared again with another type (`redef`);
    5. what the paths do with the variables (`flow`).

## Errors with no class

"nested trait not supported here", "trait declarations do not support
parameters", "'where' clauses on trait methods are not supported" and "trait
method with a return type must not use 'pass'" are about forms that the
language does not have, as is every message that `at_associatedtype`,
`at_two_comma` and `at_no_value_no_type` show. All of these but
`rf_trait_method_where`, which the model accepts, are in
`tests/parse/comptime.cases.json`, with the line of the error.

Two messages got a class here: `traitConformance` for "trait method
requirement 'f' has conflicting default implementations in 'P' and 'Q'", since
the struct lacks a method of its own, and `typeMismatch` for "cannot bind type
'M' to trait 'Copyable'", the class of a type argument that fails its bound.

## Probes

`rf_*`: inheriting and combining. `df_*`: default bodies. `er_*`: pairs of
errors. `tw_*`: one method in two traits. `ls_*`: `List[Self]` in a method of a
trait.
