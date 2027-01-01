# Extensions of a struct

`__extension P:` adds members to the struct `P`, and `__extension P(T):` also
makes it conform to the trait `T` (#2503). The feature is not documented. The
compiler has it unfinished, and Modular says so
(`modular/modular#5607`, `#7832`), so several results below look like bugs. They
are recorded as they are.

An extension **cannot be merged into its struct** before the check. It is a
declaration of its own, with its own scope, that takes part in the lookup of
the struct's members where a file sees it. Four things depend on that: which
bodies see it, what may be ambiguous, what a bare name means, and what its
traits need.

| Folder | Its rule |
|---|---|
| this one | members, clashes, copies, generic structs |
| [extensions-names](../extensions-names/README.md) | special functions, `self`, bare names in the body |
| [extensions-conform](../extensions-conform/README.md) | conformances |
| [extensions-files](../extensions-files/README.md) | which file sees an extension |
| [extensions-order](../extensions-order/README.md) | the order of errors |
| [extensions-uses](../extensions-uses/README.md) | the feature beside settled ones, and programs with their methods moved |

A probe that a README cites and its folder lacks is in another of these.

## Rule

1. **The target** is the bare name of a struct, an enum or a union: one of
   the file, an imported one or one of the prelude (`x_enum*`, `x_union*`,
   `y_*`, `l_*`). The struct may stand before or after, and may have any
   number of extensions (`b_before_struct`, `b_overload_ext_ext`).
   - An alias, a trait, a function, a constant, a module or an unknown name is
     "can't find a struct named 'N'" (`r_alias_of_struct`, `r_trait`,
     `r_dotted_name`, `r_unknown`). So `Int`, `UInt8` and `Float64` are not
     targets, since they are aliases of `SIMD`; an extension of `SIMD` gives
     its members to all of them (`r_int`, `l_float64`, `y_simd_special`).
2. **The members** are methods, static methods, initializers and `comptime`
   members, with everything that these can have in a struct (`b_*`,
   `d_init_*`). A use finds them as it finds the struct's own: on a value, on
   the type, in the bodies of the struct, in another extension and in the type
   of a field (`b_struct_uses_ext`, `b_ext_uses_ext`,
   `b_ext_comptime_in_field`). A trait's default method does not find them
   (`x_trait_default_calls_ext`). There are no fields: the
   [syntax errors](../../../docs/decisions/conformance-parse-extensions.md)
   are in `tests/parse/extension_*.cases.json`.
3. **One name twice.**
   - *Methods* of the struct and of all extensions that the body sees are one
     set of overloads (`b_overload_*`, `cl_overload_*`). Two with the same
     signature are no error by themselves. A call that both fit equally well
     is ambiguous, also when they differ only in the result, in `self` or
     `mut self`, or in a default (`r_same_sig_*`, `r_ret_differs`,
     `r_conv_differs`, `r_ambig_default`). So is a call of the initializer of
     `@fieldwise_init` and one of an extension, and a call of a trait's default
     that the struct took and one of an extension
     (`d_init_ext_clash_fieldwise_used`, `c_default_overridden_ext`). Within
     one extension the same signature twice is `duplicate`, as in a struct
     (`r_same_sig_one_ext`).
   - *Anything else*, a field, a constant or a parameter on either side, is
     `duplicate` at the member of the extension, used or not, against the
     struct and within the extension (`r_field_vs_method`, `r_method_vs_const`,
     `r_param_vs_const`, `r_const_one_ext`, `y_list_field_name`).
   - *Between two extensions* nothing is reported. For two constants, or a
     constant and then a method, the one of the first extension in the text is
     found and the other is not (`r_const_two_exts_used`,
     `cl_const_exts_before_struct`, `r_const_method_two_exts_used`), also by
     `Self.K` in the body of the second, where a bare `K` is its own
     (`u_two_const_self_and_bare`). For extensions of several files see
     [extensions-files](../extensions-files/README.md#rule). A method
     and then a constant crashes the compiler when it is called, and is an
     overloaded name when it is read (`cl_method_then_const_exts_read`):
     `typeMismatch` in `print` and `ambiguousCall` elsewhere.
4. **Copies and moves.** A copy initializer in an extension of a `Copyable`
   struct is never called by `copy()` or an implicit copy, which use the
   struct's own (`d_copy_ext`, `d_copy_ext_implicit`). `P(copy=p)` calls it
   when the struct has none (`d_copy_ext_no_trait`), and is ambiguous when it
   has (`im_copy_kw_arg`). A move initializer makes `var q = p^` ambiguous
   (`d_move_ext`).
5. **Generic structs.** `Self.T` and a bare `T` name the struct's parameter,
   a method's `where` is proved and overloads as in the struct, and `self:
   Box[Int]` limits a method to one type (`g_*`). The `where` of the struct
   itself is *not* known in the extension: using another method of the
   struct, `Self(...)` or `W[Self.n]` there is `unprovenConstraint`, unless
   the method repeats it (`hw_calls_*`, `hw_type_in_sig`, `hw_repeats`).
   Reading a field or a constant is fine (`hw_reads_field`, `hw_const`).
   - *A method may have a parameter in brackets with the name of one of the
     struct's*, which is `duplicate` in a struct
     (`g2_method_param_shadows_in_struct`). In the signature and the body the
     name is the method's (`bp_gparam_name`, `g3_value_param_*`). A call binds
     it by its place in the brackets. When it is not given there, it is the
     struct's argument of that name, before its default and without
     inferring it from the arguments (`g4_not_given`, `g4_default`,
     `g4_static_not_given`, `g3_type_param_same_name_arg`), and it cannot be
     given by keyword (`g4_keyword_given`). So `def pair[T: Writable](self, o:
     T)` in an extension of `List` takes only the type of the elements
     (`z_list_pair_T`), and with `U` for `T` any type (`g4_list_other`).
     Through the bare name of the method it is inferred as usual
     (`g4_bare_name_call`).
6. **Types of the library.**
   - Static methods and constants work on each of them, also on one with a pack
     of types (`Tuple`, `Variant`), a `Span`, a `Pointer` and an owner, and on
     the type in parentheses, `(List[Int]).one()` (`tp_*`, `l_tuple_ext`).
   - A member with the name of a parameter of the type is `duplicate`, as in a
     struct: `T` for `List`, `K` and `V` for `Dict`, `dtype` and `length` for
     `SIMD`, `ElementType` for `Deque` and `LinkedList` (`pname_*`, `pname2_*`).
   - A constant and a method of one name in two extensions are as for a struct
     (`cl_list_*`, `cl_string_*`).
   - An initializer joins the overloads of the type (`li_*`, `li2_*`). It wins
     over an own one that is generic or takes any number of arguments, as in
     `String(True)`, while `Int(3)` keeps its own. Two that fit equally well are
     ambiguous. A literal such as `[1, 2]` does not use it.
   - A method joins the overloads of the type too, as in a struct: another number
     type or another number of arguments makes it a different one, and the same
     parameters are `ambiguousCall` (`lv_*`). `with` uses an `__enter__` of an
     extension (`lv_list_with`, `lv_struct_with`).
   - In an extension of `Span`, `Self.mut` works, and a trait may ask for a static
     method (`ls_self_mut`, `ls_static_of_trait`). Its elements are in an address
     space that the extension leaves open, so a result `ref[Self.origin] Self.T`
     and a call of a method with `self: Span[Self.T, _]` are rejected
     (`ls_result_ref`, `ls_self_open`).
   - `Dict`, `Set` and `Counter` ask more of their keys than an extension can
     prove (`li3_*`). `Self()` in one is `unprovenConstraint`, also where the
     method repeats the condition or is not used, and so is a method such as
     `copy`, `add` or `pop`. `Dict[Self.K, Self.V]()` and `k in self` work.
7. **The order of errors** is in [extensions-order](../extensions-order/README.md).
   The heads of all extensions of the `main` file are checked together, at the
   turn of the first, which also decides when their conformances are there.

## Crashes and likely bugs

The compiler crashes on these, so no probe holds them. The drafts are in
`docs/conformance/compiler-bugs/issue-2503-*.json`, or others reported them.

- A docstring right below `__extension P:` (`modular/modular#8180`).
- The bare name of a constant of the extension, when the struct has
  parameters; `Self.K` works.
- A call of a name that is a method in one extension and a constant in a later
  one.
- A copy of a struct that an extension makes `TrivialRegisterPassable`.
- `__extension P(T)` where `T` needs a method that is a field or a constant of
  `P`, as for a struct that conforms itself
  (`docs/conformance/compiler-bugs/`, a field with the name of a method its
  trait requires).

Likely bugs that are not crashes: a parameter of a method with the name of one
of the struct's is not inferred (point 5), `with` skips an `__exit__` of an extension,
operators are no methods, an extension of a renamed import is never found, what
is seen depends on the order of statements, `conforms_to` is false on the type
and true in a generic function (`modular/modular#7833`), the traits' defaults
are not taken (`modular/modular#5607`), and point 5's `where`
(`modular/modular#7832`).

## Errors with no class yet

"module 'm' has no declaration 'N'" for an unknown trait, "no matching function
in implicit copy", "invalid implicit move", "functions must not declare both an
'out' argument and a return type", and "ambiguous use of 'f' as type". Only the
second and the third are new here: no other probe has them
(`c_implicitly_copyable`, `c_movable` in `extensions-conform`). "Cannot return
reference with incompatible address space" has none either (`ls_result_ref`).

## Status

All 2610 probes of the six folders are recorded, and the model agrees on all but 59.
Those are listed in the folders' `behind.json`, and the other five folders say
why they are there. In this one 23 wait (#2501):

- `u_generic_self_in_struct` has no extension: two methods of a struct, the
  second with `self: Box[Int]`. The model finds the repeated name first.
- `y_list_new_init2` makes a `List[T](capacity=...)` where `T` is only `AnyType`.
- `y_stringspan` imports `StringSlice`, and `pname2_const_complexsimd_*` import
  `ComplexSIMD`, which the model does not cover.
- `la_atomic_method` adds a method to `Atomic`. The model has no such extension, and says
  that there is no such method.
- Nine `lv_*` add a method with the name of one that the type has, or an
  `__enter__`. The model's table of the library's own methods does not give the types
  of their parameters, so it cannot tell which of the two a call means:
  - another number type, or an `Int` beside a text (`lv_list_float64`,
    `lv_string_count`), is `ambiguousCall`;
  - a method of `Deque` is not seen as the type's own, so the one of the extension
    always runs (`lv_deque_*`), and `lv_deque_rotate` and `lv_deque_append` give a
    wrong result;
  - the methods of an `ArcPointer` are left out in the same way (`lv_arc_*`);
  - `with` looks for `__enter__` only among the type's own (`lv_list_with`).
- Five `ls_*` are about `Span`: a static method called with an origin in the
  brackets, `Self.mut`, a static method that a trait asks for, and the open address
  space, which the model does not follow.
- `li3_set_literal` and `li3_set_union` make or join a set whose type of elements
  is open. The model rejects them with another class.
