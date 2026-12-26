# Feature: pattern matching, enums and unions

Part of the feature of #1810
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
This folder holds point 9 of the rule: how a type with cases is declared,
and what its values can do. [match](../match/README.md) holds what a match
does with them, the points 4 to 8, and
[match-patterns](../match-patterns/README.md) the points 1 to 3.

## Rule

9. **Types with cases.**
   - **`enum K:`** lists cases with no value, `case a`, one or more to a
     line with `;` between them (`en_one`, `en_semi`), or only
     `pass` (`en_empty`). It may also hold methods, static methods,
     initializers and `comptime` members, before or after the cases
     (`en_method`, `en_case_after_def`, `en_static`, `en_comptime`,
     `en_init`), and take traits (`en_trait`) and parameters (`en_generic`,
     [generic-cases](../generic-cases/README.md)).
     Inside it, a case `a` is written `Self.a` (`own_static_case`), and a
     parameter `X` `Self.X`, else it is
     `unknownVariable` (`un_generic_infer`).
     It has no fields (`en_var`).
   - **`union K:`** is the same, but each case has parentheses, with the
     types of the values it holds: `case one(Int)`, `case nil()` (`un_basic`,
     `un_noparen`). The values have no names and no defaults (`un_label`,
     `un_default`), no `var` and no `ref` (`oc_1`), and each is a type, not
     a value (`rb_1` to `rb_5`). Their types must be `Deinitable`
     (`un_ref_payload`).
     A union may hold itself through a list, not directly (`un_self`,
     `un_self_list`).
   - Both take the decorators of a struct
     ([small-forms](../small-forms/README.md#decorators)) but
     `@fieldwise_init` (`en_deco_*`, `un_deco_*`), and a case takes none
     (`en_deco_case`). `@align(n)` may not make the type larger than its
     cases: than one byte for an enum (`pa_7`, `pa_8`), and than the largest
     alignment of the values in a union (`pa_11`, `pa_12`, `pa_21` to
     `pa_23`). The declaration alone is no error. That comes where a program that
     runs asks which case an enum has, in a match, `==`, `hash` or `print`
     (`pa_1` to `pa_4`, `pa_6`), or makes a value of the union (`pa_14`). A
     program that only makes such an enum runs with optimization and is
     rejected without, so none is recorded.
   - **The first error of a declaration** is a decorator on a case or a field of
     an enum, the first in the text (`sa_4`, `sa_5`, `sa_11`, `sa_12`), and then
     that of the first wrong case (`rb_6` to `rb_10`): its name, its
     parentheses, a name or a default of any of its values, or a value
     (`rb_12` to `rb_14`).
   - Both stand at the top level only (`en_in_fn`, `en_in_struct`). A name
     used for two cases is `duplicate` (`en_dup`, `un_dup`), and one used
     for a case and a method has no class (`en_method_name`).
   - **A value** is `K.a`, `K.one(3)`, or `.a`, `.one(3)` where the type is
     known: a declared variable, an assignment, an argument, a `return`, an
     element of a typed list, the other side of `==` (`en_dot_*`,
     `en_eq_infer`). A case can also be reached through a value, `k.a`
     (`en_inst_case`). `K.one(...)` is a call with `var` parameters given by
     position, with the usual rules of conversion, copies and moves
     (`un_arity*`, `un_argtype`, `un_kw`; `ub_ctor_*` and `ub_conv_*` in
     [match](../match/README.md)). `K.one` with no call is a function
     (`un_nocall`). An enum's case is a value already, so `K.a()` calls that
     value: without a `__call__` it is a `missingMethod` (`en_call_case`,
     `of_*`).
   - An enum is a trivial type. It is copied implicitly, it has `==` and
     `!=` (`en_copy`, `en_eq_infer`), and it has a hash, that of the number of its
     case, so it can be a key (`pb_1`, `pb_7`). It has no other operator, no truth
     value, no `print` and no initializer of its own (`en_lt`, `en_if`,
     `en_print_no`, `en_noinit`), and may declare neither `__deinit__` nor a
     copy initializer (`en_deinit`, `en_copyinit`). Its own `__eq__` is used
     by `==`, not by a pattern `.a` (`en_eq_method`, `en_eq_method_val`).
   - A union can only be moved, unless it says more. With `Copyable`,
     `ImplicitlyCopyable`, `Equatable` or `Writable` after its name it gets
     that operation, made from those of its values (`un_copy`,
     `un_dotcopy`, `un_eq`, `un_eq_decl`), which must have it when they are
     copied (`un_copy_decl_bad`). `Writable` gives `K.b(2, x)`, and an enum
     `K.a` (`un_print*`, `en_print`). A union may have a `__deinit__`
     (`un_deinit`).
   - The values that a union holds are reached only by a pattern
     (`un_field`).

## Errors

[The classes](../../../docs/decisions/conformance-classes.md#patterns-and-types-with-cases)
says how the new ones were chosen.

| Error | Class | The compiler's message | Probe |
| --- | --- | --- | --- |
| an enum case with values | `invalidCase` | enum case 'a' must not have a payload; declare 'K' with 'union' | `en_payload`, `en_parens` |
| a union case with no parentheses | `invalidCase` | union case 'a' must have parentheses; add '()' for a case without a payload | `un_noparen` |
| a named value in a union case | `invalidCase` | labeled payloads in union cases are not supported; ... | `un_label`, `un_default`, `oc_*` |
| `var` or `ref` before a value | `invalidType` | cannot declare 'Int' without a contextual type from its initializer | `un_conv`, `oc_1` |
| a value where a type stands | `valueAsType` | expected a type, not a value | `rb_1` to `rb_5` |
| `@fieldwise_init` on either | `invalidDecorator` | '@fieldwise_init' cannot be applied to an enum | `en_deco_fieldwise*` |
| a decorator on a case | `invalidDecorator` | 'case' statement does not support decorators; ... | `en_deco_case`, `un_deco_case` |
| an alignment larger than its own | `violatedConstraint` | an 'enum' must have its discriminant as its only field | `en_deco_align`, `un_deco_align`, `pa_*` |
| a field in an enum | `invalidCase` | enums do not support 'var' fields; ... | `en_var` |
| a case and a method of one name | `duplicate` | enum case 'a' conflicts with a member of the same name | `en_method_name` |
| a union that holds itself | `recursiveStruct` | case 'a' has recursive payload type 'K' | `un_self` |
| a value that cannot be copied | `uncopyableField` | case 'a' has non-'Copyable' payload type 'M' | `un_copy_decl_bad` |
| a value that cannot end | `invalidCase` | case 'a' has non-'Deinitable' payload type ... | `un_ref_payload` |
| a copy initializer in an enum | `traitConformance` | trivial types must not declare explicit copy constructors; ... | `en_copyinit` |
| `.a` where no type is known | `caseWithoutType` | cannot resolve inferred member without a contextual type | `en_dot_noctx` |
| `.a(x)` for a value of a type without cases | `caseWithoutType` | the same; on a `Bool`, `unknownAttribute` | `p_dot_int_held`, `p_dot_bool_held`, `match_dot` |
| a pattern of another type's case | `invalidPattern` | cannot match value of type 'E' against enum case of type 'K' | `en_pat_other` |
| a pattern for no case | `unknownAttribute` | 'zz' is not a case of 'E' | `en_pat_unknown`, `un_pat_unknown` |
| a value for an enum's case | `invalidPattern` | enum case 'a' has no associated value | `en_pat_parens` |
| another number of values | `invalidPattern` | expected 1 subpattern for union case 'one', found 2 | `un_pat_arity*`, `un_pat_nil_args` |
| a union's case with no parentheses | `invalidPattern` | pattern for union case 'one' must have parentheses; ... | `un_pat_noparen`, `un_pat_nil_noparen` |
| `*` or a name in a union's case | `invalidPattern` | union case patterns do not support ... arguments | `un_pat_star`, `un_pat_kw` |

`case a = 1`, `case a, b` and a case whose name is a reserved word are
syntax errors, "enum case must have the form ..." or "union case must have
the form ...". So is an enum or a union in a function, a struct or a trait,
"nested enum not supported here". They stand in
[tests/parse](../../parse/pattern.cases.json). Two of them are recorded
here too, `en_in_fn` and `en_in_struct`, where a syntax error counts as behind.

## Probes

`en_*`: enums; `un_*`: unions. `en_dot_*`: a case written with no type;
`en_pat_*`, `un_pat_*`: patterns that name a case. The `declared*` files hold
declarations: `oa_*` and `pa_*` decorators, `ob_*` and `sa_*` those on a case,
`oc_*`, `od_*` and `rb_*` the values of a case, `of_*` calls of a case, `og_*` a
case as a function, `oh_*` and `pb_*` hashes.

## Status

See [match](../match/README.md#status).
