# Feature: reflection

The part of the feature of #1946 about what a program can ask of a type, a
function or a place in its text
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). The
type of an expression is in [type-of](../type-of/README.md).

In one sentence: `reflect[T]` answers questions about `T` with constants, so
code that uses it is ordinary compile-time code
([comptime](../comptime/README.md)), run once for each `T`.

## Rule

### The handle

1. `reflect[T]` is a type, `Reflected[T]`, whose members are all static. It
   needs no import; the name `Reflected` does (`nm_Reflected*`). `T` is one
   complete type: not a trait, a value or a generic struct without its
   parameters (`nm_trait`, `nm_value`, `nm_unbound*`). The handle may have a
   `comptime` name, not a variable, and is not called (`nm_handle*`,
   `nm_call_old`, `a_call`). Inside a generic function or a trait's default
   method, `reflect[X]` and `reflect[Self]` answer for each `X` in turn
   (`nm_gen*`, `nm_self`, `nm_trait_default`).

### Names

2. `name()` is a `StaticString`, the full name of `T` (`nm_*`, `random_*`):
   - every number type is a `SIMD`: `Int` gives `SIMD[DType.int, 1]`;
   - `Bool`, `String`, `List` and `SIMD` stand alone; every other type has
     its module in front, as in `std.collections.optional.Optional[…]`, and
     a struct of the program the name of its file, `FILE.S`;
   - the parameters follow in brackets, in the order of the declaration and
     with defaults filled in. A type is written as its own name; a number as
     value and type, `3 : SIMD[DType.int, 1]`; a `Bool` as `True`; a struct
     as its fields in braces. A string literal is its address, which has no
     text, and its length: `{{{}, 2305843009213693954}}`, where the number added to
     the 2 bytes says that they are a literal's; a list only its length, twice.
     What the compiler cannot write is `<unprintable>`: a function, `*ns` or
     `*Ts`, and an `Array` or an `Optional` as a value (`nm_fnparam`,
     `nm_vari*`, `np_literals`);
   - a pointer or a view says first whether it may change what it shows
     (`np_origins`), and a function type is
     `std.builtin._stubs.__MLIRType[<unprintable>]`;
   - `name[qualified_builtins=True]()` writes the module of the four names
     as well (`qb_*`).

   `base_name()` is the name alone, without module or parameters.
   A literal's type is named as the ordinary type (`a_tyof`).

### Fields

3. `field_count()`, `field_names()` and `field_types()` tell the fields
   declared with `var`, in that order, whether or not a name begins with `_`,
   and nothing else of the struct (`ct_*`, `mx_priv`). `is_struct()` is true
   of every type tried, since the numbers are structs too (`is_struct`).
   `Int` has one field, `String` three, an `enum` or a `union` one (`np_unions`).
4. `field_names()` is an `Array[StaticString, n]`. A constant array is not
   copied implicitly to run time, so `ns[i]` in a `print` needs
   `comptime n = ns[i]` or `comptime (ns[i])`, or the call written there
   itself (`fn_*`).
5. `field_types()` is a list of types: `ts[i]` is a type wherever one may
   stand, `len(ts)` its length, `ts.all_conforms_to[K]()` whether each
   conforms. It cannot be looped over (`ft_*`). `FieldAt[i]` and
   `Field["x"]` are the handles of one field's type, and `.T` that type
   (`fd_*`). `field_index["y"]()` is the field's number and
   `field_offset[name="y"]()` or `[index=1]` its place in bytes, as in
   [layout](../layout/README.md) (`of_*`, `mx_offset_expr`).
6. **`field_ref[i](x)` is a reference to field `i` of `x`**, with the whole
   of `x` borrowed: it is like a call of a function that returns
   `ref[x]` ([members-places](../members-places/README.md)). It can be read,
   assigned, changed in place, passed `mut` and bound with `ref`, when `x`
   can be changed (`fr_*`, `mx_ref_mut_arg`, `mx_field_ref_call`). So two
   fields of one `x` cannot be passed `mut` together, though `h.a` and `h.b`
   can (`fr_two`), a field cannot be moved out (`fr_move`), and `x` lives as
   long as the reference is used (`fr_keep`). `i` is a constant (`fr_dyn`,
   `fr_name`).
7. **In generic code the type of a field is unknown.** `field_ref[i](x)` has
   the type `ts[i]`, of which nothing is known but what a claim proves:
   `conforms_to(ts[i], Writable)` in a `comptime if` or `comptime assert`
   allows `print`, one of `Movable & Deinitable` allows `swap`, and so on
   (`fr_gen*`, `mx_diff`, `mx_copyto`, `mx_swap*`). `ts[i] == Int` does not
   make it an `Int`; `rebind[Int](…)` does (`mx_sum*`, `mx_rebind`). Where
   `X` is a known type, so are its fields' types (`mx_field_conc_in_gen`).
8. **What is known** ([comptime-if](../comptime-if/README.md), point 6;
   [comptime-params](../comptime-params/README.md), point 8). A
   `field_count()`, a comparison of field types and `all_conforms_to` are
   known, so they decide which branch exists, prove a `where` and state a
   condition of a conformance (`mx_count_known`, `mx_ty_eq_known`,
   `mx_where_count_*`, `mx_cond_conf_fields`, `mx_all_conf_where`). A name
   and `is_struct()` are constants, but not known (`mx_name_known`,
   `mx_isstruct_known`, `mx_struct_where`).
9. **A field that is not there** is an error only when the code is reached
   for that `T`, a failed instantiation (`ft_oob`, `fd_at_bad`,
   `fd_index_bad`, `of_bad*`, `fn_oob`). `field_ref[2](x)` and
   `Field["z"].T` have an unknown type instead, so the error is that of
   using it (`fr_oob`, `fr_neg`, `fd_field_bad`).

### Functions

10. `get_function_name[f]()` is the name in the source, without parameters or
    struct, of a method, a nested function or a function that came in as a
    parameter too (`ff_name*`). `f` must be one function: an overloaded name
    is rejected (`ff_name_over`, `ff_named_init`). `get_linkage_name[f]()`
    adds the file, the struct and the types of the arguments:
    `FILE::SK::f(FILE::SK)` (`ff_link*`, `np_linkage*`). A type of the prelude has
    only `::` in front, a `var` parameter a `$` behind it, and one that only a
    keyword gives its name and a `:` in front. The result and an `out` parameter
    are not told. `reflect_fn[f]` has both, as `display_name()` and
    `linkage_name()` (`np_handles`). All need an import.
    A function of the library answers alike when the library declares it once or
    all its declarations have brackets, and is `ambiguousCall` otherwise
    (`ln_*`, `ff_name_lib`). So does a method of a type of the library, named after the
    type or after a generic type without its parameters (`lm_*`): `Int.__add__`,
    `List.append`. A name that the type lacks is `unknownAttribute`. Brackets on the name are checked first: too many are
    `arityMismatch`. A type is no function (`ln_16`).

### Places in the text

11. `source_location()` gives the line and column of its own opening
    parenthesis, counted from 1 (`sl_*`, `a_loc`). In code that runs at
    compile time, and as a default argument, both are 0 (`sl_const`,
    `sl_default`).
12. `call_location()` gives the same for the call of the function it stands
    in, when that function is `@inline(.always)` or `@inline(.nodebug)`;
    with `inline_count=2` for the call one further out, with 0 for itself
    (`cl_*`). It is the place where the call opens its `(`, or, for an operator,
    where the operator stands (`cp_col_*`, `cp_in_op`, `op_*`): the sign of `-z`, the
    `+=` of `z += 1`, the `in` of `3 in z`, the `[` of `z[1]`. All comparisons of a
    chain have the place of the first operator. A method that a statement calls, such
    as `__bool__` for `if z:` or `__enter__` for `with S(1):`, has the place of the
    expression there, for a call that of its `(`. A call in the value of a constant or
    in a default value has the place 0, 0 (`cp_const_call`, `cp_default_arg`).
    A call through a variable that holds the function has the variable's place (`cp_as_value`).
    Functions that share the name of one that asks answer as they do without it, and an
    initializer may ask as well: `Z()` has the place of its `(` (`cp_over`,
    `cp_in_ctor`, `cq_over_*`, `cq_ctor_*`). An argument in brackets by place is
    `arityMismatch`, and one with another name `unexpectedKeyword`
    (`cp_pos_count`, `cq_pos_*`, `cq_kw_other`). The path of a file depends
    on the machine, so the model gives `?` for it (`cq_name_*`).

Points 2 to 7 were tested on 120 random structs, whose fields and values a
generic function printed as predicted in all; 15 are `random_*`.

## Left out

- `call_location()` in a function that is not always inlined, in `main` or
  with a count larger than the calls around it: the answer differs between
  `-O0` and `-O3`, so no program may rely on it. One that never reads the answer may
  ask (`cu_*`, `op_not_inlined`). In a default value the call has the place 0, 0 (`cu_default_named`).
- The names of types that hold an origin, a hasher or an allocator are
  recorded where they came up (`nm_ptr`, `nm_span`, `nm_coll`, `on_*`), and not
  explained. They show how the library is built.
- `annotations()` without annotations is `()` (`ann`, `np_annotations`); no probe
  declares any.
- A `String` parameter that was computed has no text in the name of a type, one from
  a literal has. The model gives the text in both cases.

## Errors with no class

| Program | Message | Class to use |
|---|---|---|
| `var r = reflect[T]` (`nm_handle_val`) | dynamic type values not permitted yet | `typeAsValue`, new |
| the failed instantiations of point 9, and `get_function_name[3]()` (`ff_name_int`) | function instantiation failed, with no reason | `failedInstantiation`, new |

These are recorded without a class, until the model step gives them one.

## Probes

`nm_*`, `qb_*`: names; `ct_*`, `fn_*`, `ft_*`, `fd_*`, `of_*`: fields;
`fr_*`: `field_ref`; `ff_*`: functions; `sl_*`, `cl_*`, `cp_*`, `cq_*`: places in the text;
`np_*`, `lm_*`: names of more types and functions; `op_*`: places of operators;
`on_*`: structs with an origin parameter;
`mx_*`: several together, as real programs use them; `a_*`: a first look.
The file's name in a recorded answer is the probe's.
