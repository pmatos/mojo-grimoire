# Feature: a member of the type that is expected, `.name`

A feature of the rule loop, one of the small forms (#1819)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). The cases of an
`enum` and a `union` have the form too: [enums](../enums/README.md). Here it names
the members of structs, numbers and the library's types.

`L` is a struct with the constants `a` and `b`.

## Rule

1. **`.name` is `T.name`**, where `T` is the type expected at that place, and `.name(…)` is
   `T.name(…)`. Any member can stand there: a constant (`own_*`), a static method, a method with its
   receiver as an argument (`place_d28`), `copy` (`as_copy`, `ar_copy`), `__init__` (`place_d40`, `in_init`), a bound of a
   number (`num_*`), a level of inlining (`level_*`). Its arguments may have names (`dl_named`,
   `ar_named_kw`), and its parameters stand in brackets as after `T.name` (`dl_params`, `el_params`, `re_params`). A constant is the value made at compile time: no initializer
   runs again (`type_b23`).
2. **The error is the one that `T.name` has**: `unknownAttribute` for a name that `T` lacks
   (`own_a9`, `type_b3` to `type_b8`), `unknownVariable` for a field (`type_b15`), `missingMethod` for the
   call of a constant (`own_a17`), `typeMismatch` for a value of another type or for a type (`type_b30`).
   A name must follow the dot, else the syntax is wrong (`tests/parse/expected_names.cases.json`).
3. **Where no type is expected**, the program is rejected: `caseWithoutType` (`own_a6`,
   `type_b9`).

### What expects a type

4. A variable, parameter, field, result, setter, default value and constant of a written type;
   an element of a list, a tuple, an array or a dictionary whose type is written (`form_c23`, `form_c24`,
   `form_c28`, `place_d34`); a parameter in brackets (`form_c37`, `form_c38`); `append` (`place_d7`).
5. An `Optional[L]` expects its own members, not those of `L` (`type_b8`, `place_d47`). An argument
   of an `Optional[L]` does the same.
6. **A chain** `.a.next()[4].v` expects the type of its start: what comes after `.a` changes the
   type of the whole, and not what `.a` is a member of (`form_c10` to `form_c14`, `place_d17`, `place_d18`).
   Parentheses change nothing (`form_c15`, `form_c16`, `place_d44`). Later calls in the chain may
   have named arguments too, or call an operator's method, `.MAX.__sub__(1)` (`dl_named_chain`, `in_sub`).
7. **An overloaded function** takes `.a` for any parameter, so the other arguments choose
   (`call_e4`, `call_e5`, `call_e7`). When they leave two declarations, the call is
   `ambiguousCall`, even if one type alone has the member (`call_e6`, `type_b26`, `type_b27`).
8. **A function with a type parameter** gets it from the other arguments (`call_e1`, `call_e2`, `call_e3`).
   With none it is `arityMismatch` (`type_b10`, `ge_one`, `ge_two`), or `noMatchingInit` when several
   functions have the name (`ge_ov`, `ge_min`, `ge_max`) or the call makes an `Optional` or a `List` (`st_optional`,
   `st_list`), and `print(.a)` is `typeMismatch` (`type_b11`, `place_d49`).

### What expects none

A comprehension expects nothing of its element, key or value, whatever the type of the whole: `[.a for i in r]` is
`caseWithoutType` (`co_*`). So is a list with `.a` in it whose type nothing tells, also as what a loop goes
through (`li_*`, `lo_*`). A tuple with `.a` in it whose type nothing tells is `noMatchingInit` instead (`un_both`,
`un_second`). A value of `.name` lies nowhere in memory: `.a^` and `.m()^` are `transferFromElement`
(`as_transfer`, `dl_transfer`), where `T.m()^` is accepted, and `ref x: T = .a` is `escapingReference` (`rf_const`, `rf_call`).

### Conditionals

9. In `x if c else y` an arm that starts with `.` has the type expected of the conditional (`own_a2`,
   `form_c3`, `place_d43`). When none is expected, it has the type of the other arm (`own_a4`,
   `own_a5`, `num_u15`). A number written out has a type of its own there, without members
   (`form_c4`, `form_c5`, `num_u14`).
10. Two such arms with nothing expected are `caseWithoutType` (`own_a6`), as they are in brackets,
   where a conditional expects nothing of its arms (`call_e12`, `call_e13`).

### Operators

11. **The right operand** is a member of the type of the parameter of the method that the left operand
   has for the operator (`form_c19`, `op_v26`, `op_v27`), and **the left one** of the type of the
   parameter of the reflected method of the right operand (`op_v22`). A comparison reflects to its
   mirror image (`op_v23`). Numbers have their own type for both (`num_u6`, `op_v4`, `op_v5`). A
   number written out counts as an `Int` or a `Float64` here (`op_v28`, `op_v29`).
12. Without such a method there is no type: `.a + b` for a struct without `__radd__` or for a
   `String` is `caseWithoutType` (`form_c18`, `type_b28`, `op_v12`). So are two such operands (`type_b22`, `form_c17`), an operand of
   `and` and `or` (`op_v19`) and that of `-`, `~` and `not` (`form_c32`, `op_v31`, `op_v32`).
13. What is expected of `a op b` says nothing about its operands (`op_v1`, `op_v2`).
14. A chain of comparisons compares neighbours. The second operand is evaluated once, before both of its
   comparisons, so it has no type (`ch_int_middle`, `ch_var_middle`, `ch_first_two`). From the third on, `.b`
   stands in each of its two comparisons by itself: it takes its type from the other operand there, which
   may be two types, and it is evaluated twice (`ch_two_types`, `ch_two_calls`). So it may not stand beside
   another `.c` (`ch_two_members`). The first and the last operand have one neighbour each (`op_v34`, `op_v35`, `ch_ends`).
   `x += .a` gives `.a` the type that `x + .a` does (`op_v30`). A struct without `__iadd__` is
   `missingMethod` first (`place_d20`).

## Status

Probed and modelled on 2026-12-25 (#1819): `MojoGrimoire.Parse.ExpectedMembers`,
`MojoGrimoire.Parse.CaseValues` and `MojoGrimoire.Comptime.ExpectedConstants`. The programs on which the
model is behind are in [`behind.json`](behind.json): a type named like a variable (`dl_shadow`), `x, y = .m(n=1), .a`
(`un_known_named`), a member that is a type or a method of a number, and the errors of `Int(.MAX)`, `String(.a)`,
`Optional[L](.a)`, `swap(x, .a)`, `abs(.MIN)` and `min(.a, .b, x)`.
