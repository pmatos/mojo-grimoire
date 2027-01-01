# Feature: comprehensions

A feature of the rule loop (#1826)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
`[e for x in xs if c]`, `{e for x in xs}` and `{k: v for x in xs}`. It
combines with loops ([iterable](../iterable/)), copies and moves
([transfers](../transfers/README.md), #1594), deaths
([destruction](../destruction/README.md), #1592), and sets and
dictionaries ([dict](../dict/README.md), #1770).

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). The first hypothesis stood: a comprehension is
the loop that it abbreviates.

1. **The loop it stands for.** A comprehension is a hidden variable, the
   nested statements in the order in which they are written, and one call:

   ```mojo
   var r = X()
   for x in xs:          # each `for`
       if c:             # each `if`
           r.append(e)   # [e for …]
           # r.add(e)    # {e for …}
           # r[k] = v    # {k: v for …}
   ```

   Everything follows from that by the rules of those statements: the
   order of evaluation (`cm_order`, `cm_order_if`), copies and moves
   (`cm_T_ref`, `cm_T_varx`, `cm_mk`, `zmcm`), deaths, the growth of the
   list, a raise that destroys the list built so far (`cm_raiseT`), and
   what a set or a dictionary does with a key that it has (`cm_set`,
   `cm_dict_dup`). There may be several `for` and `if`, in any order after
   the first `for` (`cm_two_if`, `cm_ifs`), and a comprehension is an
   expression that can stand in another (`cm_nested`, `cm_comp_in_iter`).
   Where the comprehension is all that a `var`, a `ref` or an assignment gives a
   place, `r` is that place and no hidden variable
   ([comprehension-places](../comprehension-places/README.md)).
2. **The type `X`.** Where a type is expected, `X` is that type.
   - Expected by the type of a `var`, an assignment, a field, an element,
     a `return`, through parentheses, and as an element of a list literal
     or of a tuple (`cm_ctx_lit`, `cm_ctx_assign`, `cm_ctx_field`,
     `cm_ctx_elemassign`, `cm_ret`, `cm_ctx_paren`, `cm_ctx_elem`,
     `cm_ctx_tuple`).
   - **Not** by the parameter of a call, the operand of `==`, an arm of a
     conditional expression, or the element of an outer comprehension.
     There the comprehension has the type of the next point, and
     `typeMismatch` follows if that does not fit (`cm_arg`, `cm_ctx_kw`,
     `cm_ctx_append`, `cm_ctx_eq`, `cm_ctx_tern`, `cm_ctx_nest`).
   - Any type will do that has an initializer without arguments and the
     method, one of the program too (`cm_user`, `ow_*`), and the brackets do not
     matter: `var s: Set[Int] = [x for …]` fails for want of `append`
     alone. Without the method it is `missingMethod` (`cm_ctx_set`,
     `cm_ctx_int`, `cm_ctx_array`, `cm_ctx_opt`), without the initializer
     `noMatchingInit` (`cm_user_noinit`).
   - `e` converts to the type of the element as an argument of the method
     does; `typeMismatch` if it cannot (`cm_ctx_bad`, `cm_ctx_dict_bad`,
     `cm_ctx_dict_badv`).
3. **Where nothing is expected**, `X` is `List`, `Set` or `Dict` of the
   type that `var y = e` gives `y`: `[1.5 for …]` is a `List[Float64]`,
   `["a" for …]` a `List[String]` (`cm_lit_flt`, `cm_lit_str`).
   - The exception is a **literal as the element of a set or the key of a
     dictionary**. It keeps the type of a literal, which is no key:
     `{0: x for …}` and `{1 for …}` are `typeMismatch` (`lk1`, `lk3`,
     `lk5`, `lk8`, `lk11`), and so are `"a" + "b"` and a `comptime` name that is
     declared without a type (`br_key_concat`, `br_key_const`). `True`, a
     literal as the value, and a literal with an expected type are fine
     (`lk14`, `lk2`, `lk4`, `lk9`). So are a `comptime` name that is declared with
     a type, a parameter, the variable of a `comptime for`, what a call gives,
     and an operation on one of them (`ke_*`, `ow_8`, `ow_11`, `ow_13`, `ow_14`, `tg_9`,
     `tg_11`).
4. **Scopes.** Each `for` opens a scope that holds what follows it and
   `e`, and nothing leaks out (`cm_leak`). The iterable of the first `for`
   is outside: `[x for x in x]` walks the outer `x` (`cm_scope_iter`). A
   later iterable sees the earlier names (`cm_same_target`).
   - The target is what a `for` loop takes: `x`, `var x`, `ref x`, `_`, a
     pattern, even a place such as `a[0]` (`cm_T_var`, `cm_T_refmut`,
     `cm_under`, `cm_unpack`, `cm_unpack_paren`, `cm_target_elem`, `tg_*`).
   - Moving a variable of the function out in `e` is `uninitializedUse`, as
     in a loop (`cm_xfer_out`).
5. **Where it cannot stand.** Not in the default of a parameter, and
   not where a value is computed at compile time (the error has no class).
   `[[] for …]` is `invalidType`, with an expected type too
   (`cm_empty_elem`, `cm_empty_elem_ty`).

## In the model

The model makes the loop of point 1 out of a comprehension
(`MojoGrimoire.Parse.BodyScope.comprehend`) and follows points 2 to 5
(`MojoGrimoire.Parse.compType?`). It agrees with every probe.

`br_*` are 122 more programs with sets and dictionaries, written with the
model. The rule explained all of them but for two details, which are in it now:
a `comptime` name without a type is a literal in point 3, and so are texts that
`+` joins (`br_key_const`, `br_key_concat`).

## Predictions

180 random comprehensions were each compared with the loop of point 1,
written out: lists, sets and dictionaries, up to three `for` and several
`if`, over lists, ranges, `enumerate`, `zip` and `reversed`, borrowed and
owned, with elements that print each copy and death. 176 printed the same
lines, and 2 pairs were rejected alike. The other 2 had a literal key, the
exception of point 3, which they found. 24 of them are recorded, `c1_*`
and `c2_*`. `w_with` has comprehensions in the head and in the body of a
`with`.

The element of a list literal of functions has no `__call__`, in a comprehension as in a loop, so
`[g(x="a") for g in [f]]` is `missingMethod` (`ck_*`). The model says `noMatchingInit` when the target has the name of a type and the
argument a name (`ck_string`, `ck_int`, `ck_mlir`).

## Not recorded

- Syntax errors: `[x, x for …]`, `(x for …)`, `else` after a condition, a
  comma at the end, `[*x for …]`, `[x for x]`.
- Errors that have no class yet:

  | Program | The compiler's first error |
  | --- | --- |
  | a comprehension as the default of a parameter, or as the value of a `comptime` name | `list comprehension must execute in runtime contexts; remove 'comptime' and move this into a function body` |
