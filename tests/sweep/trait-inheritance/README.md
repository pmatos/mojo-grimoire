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
   What the library gives a struct for `Equatable` and `Comparable` it gives
   also through a trait of the program (`ld_eq_library`, `ld_eq_grandchild`,
   `ld_lt_*`).
2. **`P & Q`** is met by a type that conforms to each, in any order
   (`rf_pass_comp*`). It combines traits only: with a type on the
   right it is `missingMethod`, wherever it stands, for `P & Int` calls
   `__and__` on a value that has none (`rf_comp_with_type`,
   `rf_comp_struct_list`, `rf_comp_alias_deinit`).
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
   (`rf_child_two_defaults_unused`, `rf_two_defaults_own`). **The traits of the
   library count**: `Writable` gives `write_to` and `write_repr_to`, `Equatable`
   gives `__eq__` and `__ne__`, `Comparable` also `__gt__`, `__le__` and
   `__ge__`, and `Copyable` gives `copy`, so a program's trait with a default for one
   of these needs a struct with its own (`ld_write_*`, `ld_repr`, `ld_eq`,
   `ld_ne`, `ld_le`, `ld_copy`). `__lt__`, `__len__`, `__bool__` and `__int__`
   have none in the library (`ld_lt`, `ld_len*`, `ld_bool`, `ld_int`).
7. **A default is one more overload of the struct**, unless a method of the
   struct meets the requirement, where `Self` is the struct (`df_self_*`,
   `tw_self_written`). So it stands beside methods with other
   arguments (`df_overloads`, `df_overload_hides`, `rf_default_other_args`),
   and two of which only the result differs make a call ambiguous
   (`rf_default_other_sig`, `rd_two_own`). So do two defaults that differ only there:
   no error at the struct, `ambiguousCall` for `a.f()` whatever is expected of it, and a
   call through a bound finds its trait's (`rd_two*`).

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
       (`body`), two defaults of one method (`twodef`).
       Two defaults stand where the struct does. A call of that very method in
       a function's body, which is read before, finds them there (`tx_q_use`,
       `ty_err_after`); making the struct, its other members and a signature
       that names it do not (`ty_*`);
    3. a member or a method that is missing or does not fit (`conf`, `bound`);
    4. a `comptime` member declared again with another type (`redef`);
    5. what the paths do with the variables (`flow`).

### Signatures

A method of a trait can have no `where`, whatever it asks, also with a body
(`rf_trait_method_where`, `tm_where_*`). And no function returns a reference into an argument
whose type is a type parameter, or `Self` in a trait: `-> ref[x] T` for a `x: T`
or a `mut` one is `escapingReference`, since a register-passable type
would have no memory there. With `ref x` it is fine, and so is a parameter of a type that
lives in memory (`df_ref_result_same`, `tm_ref_*`). Both errors come after those of
all bodies, and stand where nothing calls the function.

## Errors with no class

"nested trait not supported here", "trait declarations do not support
parameters", "'where' clauses on trait methods are not supported" and "trait
method with a return type must not use 'pass'" are about forms that the
language does not have, as is every message that `at_associatedtype`,
`at_two_comma` and `at_no_value_no_type` show. All of these but
the `where`, whose error comes after those of the bodies, are in
`tests/parse/comptime.cases.json`, with the line of the error.

Two messages got a class here: `traitConformance` for "trait method
requirement 'f' has conflicting default implementations in 'P' and 'Q'", since
the struct lacks a method of its own, and `typeMismatch` for "cannot bind type
'M' to trait 'Copyable'", the class of a type argument that fails its bound.

## Probes

`rf_*`: inheriting and combining. `df_*`: default bodies. `er_*`: pairs of
errors. `tw_*`: one method in two traits. `rd_*`: two defaults with other results. `ls_*`: `List[Self]` in a method of a
trait. `ld_*`: a trait of the program beside or above one of the library.
`tm_*`: signatures that a trait or a generic function cannot have.
`tx_*`, `ty_*`: where two defaults of one method are an error.
`bt_*`: a call through a type parameter whose traits ask for several methods of one
name. It is of the requirement that takes its arguments, by number, name and type, with
that trait's names and default values. `o_*`, `q_*`, `p_*` and `random_reqs_*` are more of them, with `Self` among
the types, packs, `**k` and default values, and `e_*`, `f_ct_*` and `g_*` are such calls in
compile-time values. `ga_*`: a static `f(a: Self)` and an `f(self)` are the same requirement, and either meets
the other. So two traits may ask for both, and one trait for only one
(`o_static_like_value*`). `rm_*`: several requirements of one name, where each has its own parameters after `*`
and default values. `mb_struct_*` is a struct that lists two traits with one member type.

## Status

The model agrees with all but 31 of these probes. `behind.json` lists those
(#2501):

- a requirement with a default value or brackets beside another of its name (`o_default_value`,
  `o_brackets_beside_self`), one that takes a closure (`o_struct_with_closure*`), one with `/`
  after `self` (`o_self_slash`), and two of one signature with other names
  (`o_same_names_other_trait`);
- a trait that asks for a method both static and not (`o_static_like_value_one_trait`), and a call
  of an `f(self)` that a static method meets (`ga_method_by_static*`);
- a constant that prints a struct (`p_prints_struct`);
- two defaults of one method, one of them left out (`bt_two_defaults_left_out*`);
- a parameter after `*`, a default value or `Self` in a requirement that is not the first of its name, in a struct
  without an extension (`rm_*`, six of `random_reqs_*`): the model takes those of the first one;
- seven more of `random_reqs_*`, in which a default value, a parameter after `*` or a member type
  `Self.E` of two traits stands beside other requirements of the name.
