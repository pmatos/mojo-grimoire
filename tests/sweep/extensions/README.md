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
| this one | members, clashes, generic structs, the order of errors |
| [extensions-names](../extensions-names/README.md) | special functions, `self`, bare names in the body |
| [extensions-conform](../extensions-conform/README.md) | conformances |
| [extensions-files](../extensions-files/README.md) | which file sees an extension |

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
     `cl_const_exts_before_struct`, `r_const_method_two_exts_used`). A method
     and then a constant crashes the compiler when it is called, and is an
     overloaded name when it is read (`cl_method_then_const_exts_read`).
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
6. **The order of errors** is that of the declarations of a file
   ([names-order](../names-order/README.md)), with an extension as one
   more declaration:
   - The target, then the traits, then clashes with the struct and constants
     given twice are checked when the extension has its turn, in the order of
     the text among functions with their bodies and heads of structs
     (`o_target_*`, `o_trait_*`, `ow_*_then_*`, `ow_own_dup_*`). An extension
     above its struct reports the clash too (`o_clash_ext_first`).
   - The bodies of its members, and that a special function must be a method,
     come in the round of the members of structs, in the order of the text
     (`o_ext_before_struct_error`, `ow_special_*`). They are checked in the
     `main` file, used or not.
   - Then what a trait misses, reported at the *struct* (`o_missing_req_*`),
     and then the errors of paths, in the order of the text
     (`ow_req_vs_flow`, `ow_ext_flow_then_fn_flow`).
   - Looking up a member of `P` first checks the heads of all extensions of
     `P` that the body sees, so their errors come at that use when it is
     earlier (`cl_member_use_finds_ext_error`).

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

Likely bugs that are not crashes: `with` skips an `__exit__` of an extension,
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
(`c_implicitly_copyable`, `c_movable` in `extensions-conform`).

## Status

All 1135 probes of the four folders are recorded and explained. The model has no
extensions yet, so each folder's `behind.json` lists every probe on which it
is wrong. It agrees on the others only because the extension does not matter
there, or because the program is rejected in the same way without it.
