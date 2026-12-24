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
3. **The patterns** are a literal, `== e`, `== T` for a type, a case of an
   enum, a member such as `S.A`, `p | q`, `_`, tuples part by part, and
   names (`cm_*`, `cn_*`, `co_*`).
4. **A name** is a constant, in the case and in its `if`, and after a
   `comptime guard case`. `var` and `ref` before one are rejected
   (`cm_bindvar`, `cn_ref`). The alternatives of `|` may bind a name at different
   parts, `(1, k) | (k, 1)`; the next one is tried when the `if` fails
   (`cn_ornames`, `co_orwhen`).
5. **The `if` of a case** and the condition of a `comptime guard` must be known
   when the program is built (`cm_whenrt`, `co_guardrt`).
6. **Coverage** counts for what is after the statement, such as a missing
   `return` (`cq_*`, `cm_ret*`): both values of a `Bool`, each case of an enum,
   the combinations of these in a tuple, and `_`.
7. **The block of a `comptime guard`** must leave (`cm_guardfall`,
   `co_guardnested`).
8. **One block, one meaning.** A constant may not share its name with another
   declaration of its block: a variable, an argument, the variable of a loop or a
   name of a pattern (`cs_*`, `ct_*`). A block inside may use the name again
   (`cs_ccinner`).

In a method of a struct with parameters, a name for the whole of `Self.n` cannot
be used on the pinned compiler, a likely compiler bug
([record](../../../docs/conformance/compiler-bugs/issue-1810-comptime-name.json)).
No program here has it.

## Status

Steps 1 to 4 of the loop are done, and the model follows the rule but for what
`behind.json` lists: patterns for the payload of a union or an `Optional`, for
a struct and for a list (`cn_opt`, `cn_unionmiss`, `cn_structpat`, `cm_union`,
`co_list`), which are outside the model; names of `|` with an `if` in a
`comptime guard` (`co_orguard`), or of different types (`co_ortypes`); a list
type after `==` (`cu_generic`, #1814); and a few errors about names
(`cs_generic`, `ct_nestedarg`) and missing returns (`cr_tupbool`).
