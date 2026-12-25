# Feature: patterns over values known when the program is built

Part of the feature of #1810
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)), after the
rules of [match](../match/README.md) and of [comptime-if](../comptime-if/README.md).

## Rule

1. **The statements** are `comptime match e:`, `comptime if case p = e:`, its
   `elif case`, `comptime guard c else:` and `comptime guard case p = e else:`.
   Each stands in a function (`tests/parse/pattern.cases.json` has the rest).
   `comptime while case` is rejected.
2. **Meaning.** A `comptime match` is a chain of `comptime if` and `elif`: the
   first case whose pattern matches, and whose `if` holds, is the code of the
   program, and the others are checked but not built (`cm_dead*`, `co_undefpat`).
   When none matches, nothing runs (`cm_nonex`).
3. **The patterns** are those of a `match`, with the same meaning and the same
   errors: a literal, `== e`, a case of an enum, a member such as `S.A`,
   `p | q`, `_`, tuples part by part, names (`cm_*`, `cn_*`, `co_*`), what a case
   of a union or an `Optional` holds (`hu_*`, `ho_*`), structs by name or in
   braces (`hp_*`), and lists with or without a `*` (`hl_*`). An error of a
   pattern is found whether or not anything calls the function
   (`hu_unusedbad`, `hp_unusedbad`).
   - After `[p, *b]`, `b` is a view that only compile-time code can use:
     `comptime (b[0])` and `comptime for x in b` work (`hl_starname2`,
     `hl_starfor`), and `print(b[0])` is `notMaterializable` (`hl_starname`).
   - **A type** as the subject matches `== T`, a name and `_` (`cm_types`,
     `ti_*`). Another pattern is an error: a tuple, struct or list pattern
     `invalidPattern`, `.c` and a literal `missingMethod`, since a type parameter
     has no `==` for values, `.c(x)` `caseWithoutType`, and `E.c` for a union
     `valueAsType`. No tuple holds types, so `comptime match (T, U)` is
     `noMatchingInit` (`cu_types2`, `ht_tup*`).
4. **A name** is a constant, in the case and in its `if`, and after a
   `comptime guard case`. `var` and `ref` before one are rejected
   (`cm_bindvar`, `cn_ref`). The alternatives of `|` may bind a name at different
   parts, `(1, k) | (k, 1)`; the next one is tried when the `if` fails
   (`cn_ornames`, `co_orwhen`). A name after `as` may stand for the whole subject
   alone, `case (1, 2) as t`, and is `invalidPattern` inside a tuple or a case
   (`ha_*`). What a name stands for is not copied (`ho_listpay`, `ho_movepay`).
5. **The `if` of a case** and the condition of a `comptime guard` must be known
   when the program is built (`cm_whenrt`, `co_guardrt`).
6. **Coverage** counts for what is after the statement, such as a missing
   `return` (`cq_*`, `cm_ret*`): both values of a `Bool`, each case of an enum,
   the combinations of these in a tuple or a struct, the cases of a union or an
   `Optional` when the patterns for what they hold match everything, and `_`
   (`hc_*`, `hu_ret`, `hp_ret*`). As in a `match`, the type decides: a tuple with
   an `Int` in it is covered only by a pattern for everything (`hc_mix`).
7. **The block of a `comptime guard`** must leave (`cm_guardfall`,
   `co_guardnested`).
8. **One block, one meaning.** A constant may not share its name with another
   declaration of its block: a variable, an argument, the variable of a loop or a
   name of a pattern (`cs_*`, `ct_*`). A block inside may use the name again
   (`cs_ccinner`). The names that a tuple pattern declares count too, after the
   tuple is computed (`hx_*`).

In a method of a struct with parameters, a name for the whole of `Self.n` cannot
be used on the pinned compiler, a likely compiler bug
([record](../../../docs/conformance/compiler-bugs/issue-1810-comptime-name.json)).
No program here has it.

## Status

Steps 1 to 4 of the loop are done, and the model follows the rule but for what
`behind.json` lists: a list type after `==` (`cu_generic`, `ti_or`, #1814), a text
given for an `Optional[StaticString]` (`ho_optstr`, `ho_ssct`, #1820), a list pattern
on an `Int` (`hl_notlist`), `.MAX` as a pattern (`rd_intmax`), and the class of two
errors (`ht_tupct2`, `hx_dupassign2`).
