# Feature: Variant

The probes and the rule of #2059
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`Variant[A, B, …]` of `std.utils`.

In one sentence: a variant is a struct with one place, `v["value"]`, and the
number of the type of the value in it; its methods move values into and out
of that place, and whether a type belongs to the variant is asked only when
the code that asks is made for its types.

Below, `V` is `Variant[A, B]`, `T` a type and *held* is the value in `v`.

## Rule

### Which types

1. `V` takes any types, one or more, also twice the same, also types that
   cannot move (`ct_one_type`, `ct_dup_types*`, `ct_nonmovable_*`). A type
   listed twice is found at its first place. `Variant` can be a constant
   (`comptime_v*`), and a program may have a `Variant` of its own
   (`own_variant`). `Variant` without its types is a
   parameter's type and a constructor, whose types the use fills in
   (`ty_param_bare*`, `ty_bare_ctor`), not a result's (`ty_ret_bare`).
2. **`T` is a member** if it is one of the types, exactly. Every operation
   that names or finds a `T` needs that: making a variant, `v[T]`, `isa`,
   `set`, `unwrap`, `replace`, `==`. If it is not, the instantiation fails:
   "Type does not exist in Variant" (`ct_wrong*`, `get_wrong_type`,
   `isa_wrong`, `set_wrong*`, `unwrap_bad_type`, `eq_wrongtype`).
3. So this error comes after all errors of types (`err_two_types`), beside
   the other failed instantiations (`err_two_inst`), and only in functions
   that `main` reaches: a function nobody calls or a `comptime if`
   not taken has none (`bad_unused_fn`, `gen_isa_bad_unused`,
   `bad_comptime_if`, `bad_in_method_unused`), a plain `if False` has
   (`bad_dead_branch`). `V.is_type_supported[T]()` asks without failing
   (`supported*`).

### Making one

4. `V(x)` takes one value `x`, by position or as `value=`. `T` is the type
   of `x` alone, and a literal has its usual type: `3` is an `Int`, `1.5` a
   `Float64`, `"a"` a `String`, `[1, 2]` an `Array` (`ct_int`, `ct_float`,
   `ct_strlit`, `infer_array`, `infer_dict`, `ct_tuple`). Nothing is
   converted to a member: `3` does not fit `Variant[Float64, String]`
   (`ct_intlit_*`, `infer_int_to_float`), nor `None`, whose type is not
   `NoneType`; `NoneType()` fits (`ct_none*`, `none_*`).
5. The same is an implicit conversion, wherever one may stand: an annotated
   variable, an argument, `return`, a field, an element, a default value,
   `raise`, the other side of `==` (`ct_implicit_*`, `arg_*`, `ret_*`,
   `list_*`, `dict_*`, `field*`, `default_arg`, `raise_v*`, `eq_value*`).
   `[1, 2]` is no argument for it (`ct_list_implicit`), and it is not
   followed by a second conversion, to `Optional[V]` (`optional_of_int`). An
   overload for the type itself is better (`arg_overload`).
6. `x` moves into the place once. A variable is copied first unless this is
   its last use, as for any parameter that owns its value (`owner_*`).
7. A variant of the same or other types is itself a value, so
   `V(w)` looks for the type `V` among the members (`ctor_of_*`,
   `ctor_subset`); `V(copy=w)` and `V(move=w^)` are the copy and the move.
   `V(init_with=f)` lets `f` build the value in the place (`initwith*`).

### Reading and changing

8. `v[T]` is a reference to the place. It can be read, assigned, changed in
   part, bound with `ref`, and passed `mut` (`write_*`, `ref_part`,
   `ord_mut_first`). Its origin is `v["value"]`, inside `v`: assigning `v`,
   `v.set` and passing `v` as `mut` end it, reading `v` and assigning
   `v[T]` do not (`ref_then_*`, `ref_passed_*`, `invalid_ref_*`,
   `ord_get_*`). A function that returns it says `ref[v[T]]`
   (`ret_ref*`). It is no variable, so `v[T]^` is an error (`take_elem`).
   A part of a temporary cannot be assigned (`temp_mut_get`).
9. **The wrong type.** `v[T]` of a member that is not held stops the program
   when it is reached, before the right side of an assignment runs
   (`get_inactive`, `write_inactive`, `ord_aug`,
   `ord_asg_inactive_order`). `isa[T]()` asks.
10. `v = x` assigns a new variant. `v.set(x)` destroys the old value once `x`
    is there, then moves `x` in; `v.set(init_with=f)` destroys the old value
    before `f` runs (`set_*`, `setwith`, `assign_*`). If `x` or `f` raises,
    `ord_*_raise` show what is left.
11. `v^.unwrap[T]()` moves the value out and ends `v` (`unwrap*`,
    `field_unwrap*`, `list_unwrap`). `v.replace[In, Out](x)` moves the held
    `Out` out, moves `x` in, and moves the old one once more, to the caller
    (`replace*`, `field_replace`). Both stop the program when another type is
    held (`unwrap_wrong`, `replace_wrong`). `unsafe_get`, `unsafe_unwrap` and
    `unsafe_replace` do the same without looking (`unsafe_get_bad`: the type
    must still be a member). `v^.deinit_with(f)` gives
    the held value to `f` (`deinit_with*`).

### As a value

12. Moving, copying and destroying `v` does it to the held value, once
    (`move_*`, `copy_*`, `death_*`, `swap_v`, `discard`), when a value of a
    struct would (`uninit*`, `use_after_move`, `try_*`, `cond_init`). `V` can be copied if every type can, and
    is copied implicitly if every type is; which one is held does not matter
    (`copy_MO*`, `copy_implicit_*`, `conforms_*`). The same holds for `==`,
    printing and hashing (`eq_no_equatable`, `print_not_writable`,
    `hash_no`).
13. `v == w` is true if both hold the same type and equal values; the values
    are compared only if the types are the same (`eq_*`). There is no order,
    no truth value, no length, no arithmetic and no member of the held value
    (`lt`, `v_sort`, `bool_ctx`, `len_ctx`, `ty_mismatch_*`, `unknown_*`).
14. `print(v)` writes the held value. `repr(v)` writes the types and the
    value's `repr`: `Variant[SIMD[DType.int, 1], String]('ab')`
    (`print_*`, `repr_*`). `hash(v)` is that of the pair of the type's
    number, as `UInt8`, and the value (`hash_*`).
15. In generic code the bounds of `T` decide what `Variant[Int, T]` can do;
    a missing one is "lacking evidence" (`gen_*`).
16. `match v` compares `v` with a literal by point 13; a name alone binds
    `v`, also when the name is that of a type (`match_*`).

### Brackets, names and bounds

17. **The type from the arguments.** `Variant(copy=w)` and `Variant(move=w^)`
    have the type of `w` (`vi_a01`, `vi_a02`), and so has a variable annotated
    with the bare `Variant` (`vb_b05`, `vb_b06`). One other value names no
    types to choose from, so `Variant(3)`, `Variant[](3)` and
    `var v: Variant = 3` fail as a type that is no member does (`vb_b01`,
    `vb_b03`). Elsewhere the bare name is no type (`vb_b04`, `vb_b07`,
    `vb_b08`), but `Variant[]` is one, a variant that holds nothing, wherever a
    type stands (`ve_*`).
18. **A function that makes the value.** The `f` of `init_with=f` takes
    nothing, does not raise and gives a member; its result reaches the place
    without a move. Another function, or a value, fits no initializer
    (`vi_a07` to `vi_a15`). `v.set(init_with=f)` is the same, after the old
    value is destroyed, but not with brackets (`vi_c01` to `vi_c04`).
19. **A function that ends the value.** The `f` of `v^.deinit_with(f)` takes
    one value, `var` or read, gives nothing and does not raise. The type of
    its parameter says which member is meant. Any other argument is a
    mismatch, and when another member is held the program stops before
    anything is destroyed (`vi_b01` to `vi_b14`).
20. **Types in brackets** go to the parameters in order or by name, `T`, or
    `Tin` and `Tout` for `replace`. Those left out come from the argument, but
    nothing tells `Tout` (`vi_e01` to `vi_e07`). `V.__init__[T](x)` says the type
    of `x`, which must be a `T` or a literal that becomes one: `4` for `Float64`
    (`vm_s01` to `vm_s11`). A generic type without its own brackets, as in
    `v[List]`, is a value and no type (`vb_c07` to `vb_c14`).
21. A call without a result gives a value whose type is that of `None`, which
    is not `NoneType` (`vb_c01` to `vb_c06`).
22. A method named without a call is no value (`vb_c15` to `vb_c18`, `vm_r01` to
    `vm_r20`). The members of a variant, and of the collections, come from
    1,896 names tried on each type.
23. **Bounds.** `v.copy()`, `v == w` and `v != w` need all types to be
    copyable or comparable. A type that is not breaks the constraint. When only
    type parameters are in the way, the call lacks the evidence instead. The
    same holds for dictionaries, tuples and `Optional` (`vm_p01` to `vm_p15`).

Points 4 to 13 were tested on 160 random programs of up to 16 steps, over
types that print their moves, copies and deaths: the program that applies the
points printed what the compiler's did in all. 25 are `random_*`.

## Errors with no class

| Program | Message |
|---|---|
| `case Int():` on a variant (`match_bind`) | cannot match value of type … against pattern type … |
| `case .a:` (`match_dot`) | cannot resolve inferred member without a contextual type |

## Left out

- Two failed instantiations of which the index of an array comes first: `-O0`
  reports the variant, `-O3` the index.
- `unsafe_get[T]()` and the like when another type is held: undefined.
- `linked` is rejected for a reason of its own: a loop over a list of values
  that cannot be copied.

## Probes

`ct_*`, `infer_*`, `none_*`, `ctor_*`: making one; `isa_*`, `get_*`, `ref_*`,
`write_*`, `take_*`: reading; `set_*`, `assign_*`, `unwrap_*`, `replace_*`,
`initwith*`, `deinit_with*`: changing; `owner_*`, `copy_*`, `move_*`,
`death_*`, `field_*`: owners; `eq_*`, `print_*`, `repr_*`, `hash_*`; `ty_*`,
`err_*`, `bad_*`: errors and their order; `ord_*`, `excl_*`: order of
evaluation and two uses of one variant; `gen_*`; `match_*`; `imp_*`: imports;
`vi_*`: points 17 to 20; `vb_*`: 17, 20, 21; `vm_*`: 20, 22, 23;
`parens`, `string_member`, `loop_var`, `tuple_of`, `optional_of`, `type_attr`:
a variant inside other expressions and types.

## Status

The model agrees on 559 of the 576 programs. The others are in `behind.json`
under the issue that each waits for: `v.set(x)` for a parameter `v` of the bare
type (#2059), the type of `None` and of a literal (#1598), fields of the library's
struct (#1599), and single programs of six more issues.
