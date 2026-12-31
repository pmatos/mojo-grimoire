# Feature: methods and conformances that exist only for some types

A feature of the rule loop (#1945)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): a
struct that conforms to a trait only for some of its parameters,
`struct B[X: Movable](Copyable where conforms_to(X, Copyable))`, and a method
with a `where`. When a `where` is proved is points 8 to 11 of
[comptime-params](../comptime-params/README.md); a *claim* is a condition as
there.

In one sentence: for each set of parameters, `B[...]` is the struct written
out for them, which conforms to `K` when its condition holds; in generic code
it conforms to `K` where the condition is proved.

## Rule

### The condition

1. **`K where c`** in the head of a struct makes `c` the condition of the
   conformance. `c` is written with the parameters by their plain names, and
   with constants; `Self` and the fields are not there yet
   (`tr_self_cond`, `tr_field_cond`). It may be any claim: a trait, a number,
   an equality of types, a named constant (`tr_value`, `tr_type_eq`,
   `tr_const_cond`, `im_alias`). `K & L where c` gives both (`tr_composition`).
   `where False` is `not K`, and `else "…"` adds a text for the message
   (`mv_*`, `dl_*`, `tr_else`).
2. **`conforms_to(B[Z], K)` is the claim `c`** with `Z` put in. Each proves
   the other, for `Self` within the struct as well (`gn_generic_ctif_whole*`,
   `gn_inner_from_whole`, `nw_field_gen_whole`, `ds_self_use_self`,
   `ds_where_self`). So a use of `B[Z]` as a `K`:
   - with `c` known to be true or proved: accepted (`tr_basic`,
     `gn_generic_where`, `gn_generic_ctif`, `cp_nested`);
   - with `c` known to be false, or neither: rejected as for a struct that
     does not name `K` (`tr_bad_bound`, `gn_generic_nobound`,
     `ds_self_use_bad`). A condition whose value could be computed but that is
     not known, such as `sq(n) > 3`, holds nowhere (`tr_value_unproved`,
     `tr_build_cond`), though `comptime if` sees its value
     (`gn_known_unproved`, `gn_ctif_unproved`).
3. **A trait and its parents.** A condition for `L(K)` gives `K` too
   (`tr_inherit`). Where `K` is listed as well, the condition of `L` must
   prove that of `K` (`in_parent_weaker`, `in_missing_cond_parent`,
   `in_ic_only`); where `K` comes from two listed traits with different
   conditions, it must be listed itself (`in_two_children*`). A trait listed
   twice must have the same condition (`in_same_twice`, `tr_two_conds_*`,
   `tr_uncond_and_cond`). In claims, `conforms_to(X, L)` proves
   `conforms_to(X, K)` but not the reverse, and `K & Copyable` is the `and`
   of its parts (`im_child`, `im_parent`, `im_comp`, `gn_t_*`).

### What the struct must have

4. **Requirements are checked once, at the declaration, with `c` known**,
   whether or not the struct is used. For each requirement of `K`, take the
   methods of the struct with its signature, without those whose `where` is
   false under `c`:
   - one left, with its `where` proved: it is the one (`tr_method_*`,
     `im_ge`, `im_and`, `im_or`, `im_overload_cond`, `ov_cond_rev`);
   - one left, not proved, or more than one, even if one has no `where`:
     `traitConformance` (`tr_method_stronger`, `tr_uncond_method_where`,
     `im_overload_cover`, `im_overload_plain`, `ov_cond_two_fit`);
   - none: the trait's default, or without one `traitConformance`
     (`tr_missing`, `ov_default_*`).

   A `comptime` member that the trait asks for is checked in the same way
   (`tr_comptime_*`). With a condition known to be false nothing is checked
   (`tr_missing_false`, `im_const_false`).
5. **Defaults of `K` exist only where `c` holds** (`tr_default*`,
   `ov_default_call*`). Two traits may give one default each when their
   conditions exclude each other (`ov_conflict_*`). The struct's own methods
   exist for all parameters, unless they have a `where` of their own
   (`tr_method_nowhere`, `tr_static`). A default stands beside a method of the
   struct with the same name and other parameters, as one more overload
   (`ov_default_other_sig`, `cd_overload_*`). Where the condition is false, a call that
   only the default fits is `noMatchingMethod` beside such a method
   (`cd_overload_cond_bad`), and `violatedConstraint` without one
   (`cd_overload_cond_bad3`). A method with a `where` meets a requirement or hides a
   default only if the conformance has that condition (`cd_cond_conf_own_where*`,
   `cd_own_where*`, `cd_other_where`, `cd_two_overloads`). Otherwise the
   struct is `traitConformance`. A call `b.h()` where the condition of the method is false is
   `violatedConstraint` before that, unless the trait has a default for `h`, which such a call
   then finds: there `traitConformance` is the only error (`tr_default_own_where2`, `standing1_*`).
6. **Bodies know the `where` of their own method and that of the struct's
   head, not the condition of a conformance.** So a method that uses `K` of
   `X` repeats the condition (`tr_method_nowhere_body`, `tr_comptime_dep`,
   `cp_user_copy_nowhere`, `us_self_call*`, `nw_wrap_head_where*`), and so
   does a `__deinit__` of a struct that is `Deinitable` under a condition
   (`dl_user*`).
7. **Copying, moving, ending.** The copy constructor that the compiler
   writes needs every field to be copyable with `c` known, implicitly for
   `ImplicitlyCopyable`, used or not (`cp_weak_cond`, `cp_uncond`,
   `cp_wrong_cond*`, `nw_field_*`). A struct that is not `Deinitable` for its
   parameters must be used up by a method (`dl_cond_close`), and one with a
   field that may not be needs a condition itself (`dl_field_uncond`,
   `nw_dl_field*`). Every copy, move and death is then that of the struct
   written out (`cp_*`, `ov_loop`, `ov_ret`, `values_*`). A `Writable`
   without a condition is accepted, and its default `write_to` fails when it
   is reached with a field that cannot be printed (`us_print_uncond*`,
   `us_print_weak`).

   `B(copy=b)` and `B(move=b^)` copy and move as `b.copy()` and `b^` do, with the
   parameters taken from `b` or in brackets, whether the struct writes these
   constructors or not (`cf_*`). `Defaultable where c` gives the struct the
   constructor `B[X]()` where `c` holds (`dc_*`).
8. **A claim gives a type parameter all that its bound would**: under
   `where conforms_to(Z, K)`, or in a `comptime if` that asks it, `Z` has the
   methods, the static methods and the constructors of `K` (`zc_*`).
   **`Deinitable` is different**: a `comptime if` or a `comptime assert` that asks
   for it gives an end to what is made after it (`dd_if_local`), never to what is there
   already. So a `var` parameter must be given away on each way through the body, also in the
   branch where the claim holds (`dd_if_*`, `dd_assert`, `dd_called`, `cd_drop_*`).
   A `where` holds from the start (`dd_where`).
   **What a claim gives ends with it.** It holds in the method with the `where`, in the
   branch of the `comptime if`, or from the `comptime assert` to the end of its block. Before,
   after, in the `else` or `elif` and in other methods, `Z`, `B[Z]` and `List[Z]` have what
   they had, and each use has the error of point 11 (`ce_*`). After
   `comptime if not conforms_to(Z, K): return` nothing more is known than before
   (`ce_not_return`). The same holds for `B[M]` of a type `M` that is known
   (`nv_after*`, `nv_*_after`, `nv_other_fun`).

### Using a method with `where`

9. The `where` of a method, operator, subscript, constructor or static method
   is checked last, after its arguments (`us_unknown_vs_where`,
   `us_arity_vs_where`), and an operator needs no trait for it
   (`us_bool_noconf`, `us_add`, `ds_subscript`). Under a condition known to be
   false everything is proved, so a call in a branch that cannot be reached
   is no error (`ds_ctif_method`, `ds_dead_branch`).
   It does not matter which condition is false: `False`, `1 > 2`, `M == Int`, or
   `conforms_to(M, L)` for a type `M` that lacks `L`, or the `else` of a true one
   (`nv_false_*`, `nv_order_*`, `nv_type_*`, `nv_other_*`, `nv_*_else`). All that has a
   condition is there: methods with a `where`, defaults, and the conformances of `B[M]`,
   `List[M]`, `Optional[M]` and `Tuple[M]` (`nv_struct_*`, `nv_list_*`, `nv_optional_copy`,
   `nv_tuple_copy`). What has none is not: `M` and a type parameter `Z` get no
   methods, and `M` meets no more bounds (`nv_m_*`, `nv_bound_m`, `nv_trait_bound_m`,
   `nv_z_copy`), though `Z` meets any (`nv_z_bound`). An implicit copy of `B[M]` needs a
   struct that names `ImplicitlyCopyable` (`nv_struct_implicit`). Such a branch does not
   change the rest of the program (`kc_*`), and a variable that must be destroyed by a call may be left
   in it when it ends in `comptime assert False` (`as_*`).
   Braces use such a constructor as a call does: `var h: Holder[Int] = {1}` works, with
   conversions, in an assignment and for an argument, and is `noMatchingInit` when the
   condition is false (`br_*`). The model finds no constructor there (`behind.json`, #2501).
10. **Overloads may differ in `where` alone.** The one whose condition holds
   is called; two that hold are ambiguous, even when one says more than the
   other (`us_over*`, `us_init_overload`).

### Which error

11. | Use | Class |
    |---|---|
    | method, operator, subscript, `if b`, condition false | `violatedConstraint` (`tr_bad_method`, `us_eq_bad`, `us_bool_bad`, `cp_copy_bad`) |
    | the same, neither known nor proved | `unprovenConstraint` (`us_self_call_bad`) |
    | bound of a function or of a type | `typeMismatch` (`tr_bad_bound`, `us_dict_bad`) |
    | `print` | `notPrintable` (`us_print_bad`) |
    | implicit copy | `implicitCopy` (`cp_implicit_bad`) |
    | `b^` | `notMovable` (`mv_cond_bad`) |
    | constructor, `B(copy=b)` included | `noMatchingInit` (`us_init_where_bad`, `cp_ctor_form_bad`, `dc_cond_no`) |
    | the same, neither known nor proved | `unprovenConstraint` (`cf_generic_no`, `dc_generic_no`) |
    | no overload holds | `noMatchingMethod` (`us_over_none`) |
    | left at the end, not `Deinitable` | `missingExplicitDestruction` (`dl_cond_bad`) |
    | a copy constructor that cannot be written | `uncopyableField` (`cp_uncond`) |
    | a head that breaks point 3, or `conforms_to(X, S)` for a struct `S` | `traitConformance` (`tr_cond_struct`) |

    Names in the head come first, in the order of the text, a trait before
    its condition (`or_order_7`, `or_order_8`); then the types in bodies;
    then missing copy constructors; then missing requirements
    (`or_order_1` to `or_order_6`).

Points 1 to 10 were tested on random programs: 290 with random conditions,
whose acceptance and error the rule predicted in all, and 100 pairs of a
generic struct and the same structs written out, which behaved alike. 45 of
the first are `random_*`, 20 of the second `values_*`.
Points 8 and 9 were tested with the reflection and the questions about the build
(#1946, #1947) on 260 random programs that combine them; 20 are `mx_*`.

For the model: compile-time code already gives each `B[...]` a copy of the
struct. The copy lists the traits whose condition is true for it and drops
the methods whose `where` is false; only the one check of the generic struct
(points 4 and 6) needs the prover.

## Probes

`cp_*`, `mv_*`, `dl_*`: copying, moving, ending; `tr_*`: a trait of the
program; `us_*`: the traits of the library and calls; `gn_*`, `st_*`: generic
code; `nw_*`: a struct inside another; `in_*`: traits with parents; `or_*`:
which error is first; `im_*`, `ov_*`: which method meets a requirement;
`ds_*`: defaults and `Self`; `cf_*`, `dc_*`: the constructors that copy, move
and take nothing; `zc_*`: what a claim gives a type parameter; `ow_*`: a
requirement and overloads with a `where`; `cd_*`: a default beside other methods;
`dd_*`: what a claim of `Deinitable` ends; `ce_*`: where a claim ends; `nv_*`: a
branch that never runs; `kc_*`: what a condition leaves as it was; `as_*`: a false
`comptime assert`; `mx_*`: random programs. Many names end in `_bad` for a condition that was
expected to be false; `Int` has a `__len__`, so for `us_sized_bad`,
`us_add_bad`, `us_sub_bad` and `us_call_bad` it is true.
