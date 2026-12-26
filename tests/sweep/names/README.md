# Feature: name resolution

A feature of the rule loop (#1597)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
It says which declaration a name refers to, which names may be declared
twice, and when the compiler checks a declaration, which decides the error
that it reports first. This folder holds scopes and lookup, the points 1 to
9 below. [names-order](../names-order/README.md) holds the order in which
declarations are checked, and [names-values](../names-values/README.md) the
name of a type, a function or a module used where a value is expected.
What the grammar allows, and where, belongs to
[syntax](../syntax/README.md) (#1600).

## Rule

This rule explains the recorded result of every probe in the folder (steps
1 to 3 of the loop). The hypothesis was that a name refers to the
declaration that the compiler resolves for it at the point of use, whatever
the order of declarations, and that a program can redeclare the prelude's
names. The second half held. The first is true at the top level of a file
only: inside a function the order of the text decides.

1. **Lookup.** A name is looked up from its use outward. In each block
   around it, only the names declared **before** the use, in the text,
   count. Then come the names of the file, in any order, then those of a
   `from m import *`, then the prelude's. There is one space of names for
   variables, functions, types, traits, `comptime` constants and modules
   (`dup_*`), and case matters (`case_sensitive`).
   - So a use before a local declaration sees the outer name:
     `print(f())`, then `var f = 2`, calls the function
     (`fn_before_local_var`, `prelude_var_before_use`,
     `comptime_local_shadows_file`), and with no outer name it is
     `unknownVariable` (`local_before`, `comptime_local_before`).
   - A declaration is not in scope in its own right side:
     `var x = x + 1` reads the outer `x`, and so do `var len = len(xs)`,
     `for xs in xs` and `ref a = a` (`shadow_self_init`,
     `local_self_init`, `self_named_*`, `for_iter_self`).
2. **Blocks.** Each body of `if`, `elif`, `else`, `while`, `for`, `try`,
   `except`, `finally`, `with` and `comptime if` or `for` is a block, whose
   names end with it (`if_else_scopes`, `else_sees_then`,
   `except_sees_try`, `try_else_sees_try`, `finally_sees_try`,
   `for_else_scope`, `while_scope`, `ct_if_scope`). The test of a `while`
   does not see the names of its body (`while_cond_scope`).
   - The variable of a `for`, an `except` or a `with` belongs to the body's
     own block (`loopvar_after`, `except_after`, `with_as_after`), and that
     of a comprehension to the comprehension, from its `for` on
     (`compr_scope`, `compr_after`, `comp_*`).
   - An inner block may declare a name of an outer one again
     (`deep_shadow`, `param_redecl_inner`, `gparam_redecl_inner`). The same
     block may not: any two of `var`, `ref`, `comptime`, an import, a
     parameter, a generic parameter, an `out` result and the variable of
     the block are `duplicate` (`param_redecl`, `loopvar_redecl`,
     `except_redecl`, `out_name_redecl`, `ref_name_redecl`,
     `comptime_local_dup_var`, `imp_local_var*`, `tuple_unpack_dup`).
     A variable, a constant or a nested function right in a method's body
     cannot take the name of a parameter of the struct either
     (`param_again_*`, `struct_param_again_*`).
   - A name of nothing in the type or the value of a `var` comes before its
     `duplicate`, and one in a `comptime` after it. A wrong type of the value
     comes after both (`param_again_order_*`, `import_again_order_*`).
   - `_` can be declared any number of times and never read
     (`underscore_var`, `underscore_for`, `underscore_read`).
3. **Setting an unknown name.** `x = 1` with no `x` in scope is an error of
   its own, "implicit declaration of 'x' is not allowed", which has no
   class yet; the right side's errors come first (`implicit_*`,
   `tuple_implicit`). A name that is in scope but is not a variable is
   `immutablePlace`, and that comes before the right side
   (`fn_name_implicit`, `struct_name_implicit`, `comptime_assign`,
   `param_assign`, `loopvar_assign`). `x += 1`, `x.y = 1` and `x := 1` read
   `x` first, so an unknown one is `unknownVariable` (`aug_unknown`,
   `attr_unknown`, `walrus_new`).
4. **Parameters.** A parameter is in scope for the types of the later ones,
   the result type and the body, but not for its own type or default. So in
   `def g(Int: Int, b: Int)` the second `Int` is the parameter, which is
   `valueAsType` (`param_type_name*`, `param_type_struct*`). A default
   cannot use another parameter, which is `valueAsType`
   (`default_earlier_param`), and sees every name of the file
   (`default_fn_later`, `default_self_name`). Generic parameters are in
   scope from left to right (`gparam_earlier`, `gparam_later_ref`).
5. **The file's names.** Any order works, in bodies, types, defaults and
   constants (`use_before_*`, `struct_type_later`, `comptime_on_later`).
   Each name is declared once; only functions may share one, as overloads
   (`dup_*`, `dup_fn_fn_diff`). `std` is taken, so declaring it at the top
   level is `duplicate`, while a local may have the name (`std_*`).
   - An import at the top level counts for the whole file
     (`imp_after_use`), and one in a function from its place on
     (`imp_local_before`). The same thing imported twice is one name
     (`imp_twice*`). A name imported and declared in the file is
     `duplicate` (`imp_def_before`, `imp_struct_same`); using a name that
     stands for two different imported things is "ambiguous", with no class
     (`imp_as_same`, `imp_struct_same_before`).
   - `from m import *` gives way to the file's declarations and to named
     imports (`star_struct`, `star_comptime`, `star_as_conflict*`,
     `imp_star_def`).
   - A **module found inside a package** (`from std import bit`) is an
     exception: as the second import of a name it is never ambiguous. The
     name then means the module, and no longer the function, type or
     constant imported before. It keeps its meaning if that is another such
     module or a struct of the file. In the other order the name is
     ambiguous (`lib_taken_*`, `lib_name_*`, `taken_*` in
     [modules](../modules/README.md)).
   - `import std.math` makes `std.math` usable, and nothing else: without
     it `std.math.pi` is an error, and `import std.math as m` binds `m`
     alone (`imp_module*`, `imp_std_sub_other`). What a module lacks is an
     error with no class.
   - **What a package of the library has** is a fixed list: the names of its
     own file, and its modules (`lib_has_*`, `lib_lacks_*`, `lib_member_*`).
     The list was read from the completions of the language server and then
     checked with the compiler, each of 2,700 names in each of the 40
     packages, for `from p import n` and for `p.n`. A name of the prelude in
     a package is the same declaration, with a few exceptions such as `map`
     in `std.algorithm`.
6. **The prelude's names are ordinary.** Each of the 169 names tried can be
   declared again as a function, struct, trait, constant, variable,
   parameter, loop variable, field or method (`prelude_*`; each numbered
   probe holds about 24 names). The exceptions are `None`, which is not a
   name, and `std` at the top level.
   - The new declaration hides the old one entirely: a function named `len`
     leaves no overload of the prelude's (`len_hidden_whole`,
     `print_overl_hides`, `imp_prelude_name_whole`, `iter_hidden`).
   - The language's own uses do not go through names. A literal, a
     condition, a `for` loop, `raise` and a default conformance keep the
     library's types and functions whatever the program declares
     (`int_struct`, `bool_struct_cond`, `string_struct`, `error_struct`,
     `copyable_trait`). A literal then does not fit the program's `Int`
     (`int_struct_ann`, `int_struct_param_lit`).
   - **A name in its own declaration is itself.** `def Int() -> Int` uses
     the function `Int` as a type while it is being resolved, which is
     `recursiveStruct`, as are `struct Movable(Movable)`,
     `comptime Int = Int`, `trait T(T)`, `struct S(S)` and a struct with
     itself among its fields (`inherit_cycle_*`, `own_field_*`, `int_fn`,
     `movable_struct_self`, `int_comptime_self`, `trait_self`). `def Int()
     -> Bool` is fine (`int_fn_bool`), and `Int` is then no type anywhere in
     the file (`int_fn_ann`, `valueAsType`).
     One case is `duplicate`: with `@fieldwise_init`, a struct whose only
     field is of its own type gets two initializers of one form.
     A struct with an `Optional` of itself as a field needs itself as well. One with a `List`,
     a `Dict` or a pointer to itself does not (`optional_self_*`).
   - An imported name replaces the prelude's in the same way
     (`imp_prelude_name`), and so do a local constant and a parameter in
     brackets (`prelude_again_*`).
   - **Brackets on a type or a function that takes no parameters** are
     `arityMismatch` where a type stands, whatever they hold, and on a trait
     `notAList`. The errors of the type's own declaration come first
     (`brackets_*`). On a name that nothing declares or imports, that is the error,
     whatever the arguments after the brackets are: `foo[Int](x=zz)` (`brackets1_*`).
7. **Members are never found by a bare name**, in any part of the struct.
   - A bare field, method or constant refers to the local, file or prelude
     name that is spelled so (`m_bare_*_file`, `m_bare_field_local`,
     `m_bare_field_prelude`). With none, it is `unknownVariable`, with the
     hint "did you mean 'self.'" (`m_bare_field`, `m_bare_method`,
     `m_bare_static`, `m_comptime_bare`, `trait_bare_method`).
   - A generic parameter of the struct is `unknownVariable` when bare, even
     when the file has a name spelled so (`m_gparam_bare`,
     `m_gparam_bare_file`), and a method's parameters and locals may not
     take its name (`m_struct_param_param`, `m_struct_param_var`), except
     in an inner block (`m_struct_param_inner`).
   - `self.x`, `Self.x` and `S.x` find members in any order, those that a
     trait gives included (`m_later_method`, `m_comptime_later_comptime`,
     `trait_comptime_self`, `m_trait_default_later`).
   - A struct's members share one space: two of one name are `duplicate`,
     but for methods, which overload (`m_dup_field`, `m_field_method`,
     `m_gparam_*`). A member may have the name of a type, and the type
     keeps its meaning in the struct (`m_field_type_name`,
     `m_method_type_name`).
   - `Self` outside a struct or trait is `unknownVariable`
     (`type_Self_free`). `self` is only a parameter's name (`self_free`,
     `m_self_other_name`).
8. **`except N:`** handles the type `N` when `N` is the bare name of a
   struct, and otherwise names the error, even when `N` is a constant that
   holds a type, a generic parameter, a function, a trait or a module
   (`ex_*`). Modular documents this, as a legacy form of
   `except as e:`.
9. **`comptime` constants** follow the same scopes (`comptime_local*`,
   `local_type_alias*`, `lz_param_shadow`). A constant that needs itself is
   `recursiveStruct`, reported at the one entered first
   (`comptime_self`, `comptime_cycle`), and one that uses a variable or a
   parameter is `valueAsType` (`ct_local_from_*`).

`random_*` are ninety programs from a generator of scopes, written after
the rule: a small predictor of these points gives the recorded result of
each, and gave the line and class of 500 more that are not recorded.

A constant may be called like any value: `comptime g = 5` and then `g(1)` is
`missingMethod`, after the errors of the arguments (`call_const_*`).

## Folded issues

Each is explained by the rule; its programs are probes.

- #790, #839, #873 and #951: the order in which declarations are checked,
  in [names-order](../names-order/README.md#folded-issues).
- #926, a struct or function that takes a prelude name: point 6. `Int`,
  `std` and `Movable` are not special; a name in its own declaration is
  itself, and `std` is taken (`int_fn`, `std_fn`,
  `movable_struct_self`).
- #1297 (`i1297`): the compiler no longer reports a type inside a function
  type first. It gives the error that the model gives.
- #1514 (`i1514`): the name of a type as an index, in
  [names-values](../names-values/README.md).
- #1111, `deinit(x^)` and `abs(x)`: `deinit` and `abs` are ordinary prelude
  functions, which a program can call and hide (`deinit_call`,
  `deinit_hidden`, `g1111_abs` in names-order).
- #1505, `iter(xs)` and `reversed(xs)`: also ordinary functions
  (`iter_for`, `iter_stored`, `rev_for`, `rev_stored`). A program's own
  `iter` is used where it is called and not by a `for` over a list
  (`iter_hidden`, `iter_implicit_not_hidden`).

## Errors with no class yet

The model step needs a class, or a ruling, for each of these.

| Error | The compiler's message | Probe |
| --- | --- | --- |
| setting a name that is not declared | implicit declaration of 'x' is not allowed; add 'var' to declare a new name | `implicit_decl` |
| an `except` of a type that the body does not raise | unhandled error types in try body: 'Error' | `ex_type_string` |
| a name that the imported module lacks | package 'math' does not contain 'nope' | `imp_missing` |
| a member that the module lacks | package 'std' has no declaration 'math' | `imp_module_as_orig` |
| an unknown module | unable to locate module 'nope' | `imp_module_missing` |
| two different things imported under one name | import of 'Set' is ambiguous | `imp_struct_same_before` |
| an unknown trait after a trait's or struct's name | module 'p' has no declaration 'Nope', where `p` is the program's own file | `tp1` in names-order |

The messages of names used as values are in
[names-values](../names-values/README.md#errors-with-no-class-yet).

## Left out

- Four likely compiler bugs, drafted under #177
  (`docs/conformance/compiler-bugs/issue-1597-*.json`): a local `comptime`
  takes the value of a later one of the same name unless it is used in
  between; an unused `comptime` in a nested block is never checked; the
  compiler crashes on `except Optional:`, and on a program's own trait
  `Deinitable` when the file's name sorts before `std`. The model needs a
  meaning for the first two only, and point 1 is the one proposed: a local
  `comptime` sees what is declared before it.
- Syntax errors, such as `def f(_: Int)` or a `struct` in a function, which
  belong to #1600.
- Nested functions and their captures ([closures](../closures/README.md)).
- Three forms that the model reads but does not print back as the same
  program, which the Lean build checks for every program here. The model step
  should fix the printer and add them: a method of a program's own trait
  named `List` or `Array` (its `self` is printed with a type, `self: List`), a
  list literal as a generic argument, `g[[1], 3]()` (printed as `?`), and a
  default on one overload when another has a parameter of the same name
  (printed on both). The probes have near forms without the problem.

## Status

Steps 1 to 5 of the loop are done
([design](../../../docs/decisions/semantics-names.md)). Of the 1,131 probes here
the model agrees with 1,125. The others wait for another feature, whose issue is
beside each in this folder's `behind.json`, such as a
few names of the library (`lib_random_11`, #2079). On 1,400 random programs with imports
(`lib_random_*` are 60 of the kind) the model gives the compiler's output, or its first error at the same
line, in each of the 1,140 that it reads.
