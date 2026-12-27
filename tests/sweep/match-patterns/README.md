# Feature: pattern matching, the statements, the patterns and coverage

Part of the feature of #1810
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
This folder holds the points 1 to 3 of the rule: which statements match,
which patterns they take, and when the cases cover every value.
[match](../match/README.md) holds what a match does, the points 4 to 8,
and [enums](../enums/README.md) the types with cases, point 9.

## Rule

1. **The statements.**
   - `match e:` holds one or more `case p:` or `case p if c:`, indented or
     at the column of the `match`, and nothing else: no `else`, and no
     other statement between two cases. The body may stand on the line of
     its `case` (`mt_case_flush`, `mt_oneline`, `mt_comment`). `e` may be a
     tuple with no parentheses. `break` and `continue` in a case belong to
     the loop around the `match` (`mt_break`, `mt_break_noloop`).
   - `if case p = e:` and `elif case p = e:` stand among other `if` and
     `elif` (`ic_*`), and `while case p = e:` evaluates `e` before each turn
     (`wc_*`). Each is a statement, never an expression, and takes no
     further condition. After `=` the expression runs to the colon, so
     `if case .some(x) = o and b` matches the `Bool` that `o and b` gives
     (`ic_and`). A tuple pattern here needs its parentheses.
   - `guard c else:` runs its block when `c` is false, and
     `guard case p = e else:` when `p` does not match (`gd_*`). The block
     must leave by `return`, `raise`, `break` or `continue`, or by a call
     that never returns (`gd_abort`): "guard 'else' block must not fall
     through" (`gd_fallthrough`, `gd_fall_if`).
   - The names of a `case`, `if case` or `while case` hold in its body and
     its `if` clause only (`ic_scope`, `wc_scope`), and may hide a variable
     (`p_name_shadow`). They share the scope of the body: declaring one
     again there is `duplicate` (`sb_decl_in_case` in the other folder). The
     names of a `guard case` belong to the block around it, so there they
     may not be declared twice, and the `else` block does not see them
     (`gd_shadow`, `gd_twice`, `gd_redecl`, `gd_scope_else`,
     `gd_block_scope`).
   - `match`, `case`, `guard`, `enum` and `union` are reserved words.
   - `comptime match` takes the same cases, over a value known when the
     program is built, or over a type with `== T` (`cm_*`,
     [comptime-match](../comptime-match/README.md)).
2. **The patterns.**

   | Pattern | Matches | Probes |
   | --- | --- | --- |
   | a literal: number, negative number, string, `True`, `False` | a value equal to it | `p_neg`, `p_float*`, `p_strlit`, `p_str_concat` |
   | `== e`, or a member such as `p.x` | a value equal to `e` | `p_eq_*`, `p_member` |
   | `_` | anything | `p_wild_read` |
   | `a`, `var a`, `ref a` | anything, and names it | `p_var_name`, `p_type_name` |
   | `p`, `q` with or without `( )` | a tuple of that length, part by part | `tu_*` |
   | `S(x=p, y=q)`, `{x = p}` | a struct, by any of its fields in any order | `st_*` |
   | `.c`, `E.c`, `.c(p, q)`, `E.c(p, q)` | the case `c`, then its values | `op_*`, `un_pat_*` |
   | `[p, *a, q]` | a list of that length, or at least that with one `*` | `li_*` |
   | `p \| q` | what `p` or `q` matches | `p_or_*`, `li_or*` |
   | `p as a` | what `p` matches, and names it | `p_as_*`, `p_or_as*` |

   - `,` with no parentheses binds loosest, then `as`, then `|`
     (`tu_as_noparen`).
   - **A literal or `== e` is tested by `subject == value`** under the usual
     rules, so the value may be converted, and a type with no fitting `==`
     is the error of that call (`p_int_str`, `p_bool_int`, `p_int_float`,
     `p_u8_big`, `p_opt_lit`). After `==` stands one operand, such as a name, a member,
     a call or an expression in parentheses. Any other expression, `+3` and
     `None` included, is "expression is not a valid match pattern" (`p_plus`,
     `p_expr`, `p_eq_expr`, `p_eq_and`, `p_eq_cmp`, `p_tstring`,
     `op_none_lit`).
   - **`.c` for a type without cases** is `== T.c`, where `T` is the type of the
     subject: a member of `DType`, `Int.MAX`, or a constant of the program's own
     struct (`rd_dt*`, `re_*`). It is tested again in each case that has it
     (`re_own`), and `.c()` is `caseWithoutType` (`re_mk`). A value takes the same
     `.c` from the type expected of it: beside an operator, in a declaration, an
     argument, a list or tuple with a type, a `return` or an assignment
     (`rb_*`, `sb_*`). What is wrong with `T.c` is wrong with it. In a conditional,
     each side takes the type expected of the whole, or else that of the other side
     (`tb_*`, `ub_*`).
   - A type can be the subject too, `match T: case ==Int:` (`ti_matchrt*`, and
     `ta_*` in the other folder).
   - **A bare name always binds**, even one that already names a variable
     or a type (`p_name_shadow`, `p_type_name`). One name twice in a pattern
     is `duplicate` (`p_name_twice`), and a value after `==` does not see the
     names of its own pattern (`z_eq_binds`).
   - `var (a, b)` and `ref (a, b)` give the word to every name inside
     (`p_var_tuple`, `p_ref_tuple`). `ref` needs a value that has a place,
     else it is `escapingReference` (`p_ref_tmp`).
   - The sides of `|` bind the same names, each of one type and one kind
     (`p_or_names*`).
   - A struct pattern names stored fields, and never by position
     (`st_pos`, `st_method_field`). `S()` matches every `S` (`st_empty`). A
     generic struct needs its arguments, `G[Int](v=p)` (`st_generic*`).
   - A union's case takes exactly one pattern for each value. `.some` alone
     matches any `.some(...)` of an `Optional`, which the program's own
     unions do not allow (`op_some_noparen`, `un_pat_noparen`).
   - A list pattern works on any type that is `Sized` and has a subscript,
     and calls `len`, then the subscript for each element it needs
     (`li_custom`, `li_array*`). `String` and `Set` are out (`li_string`,
     `li_set`). A number that is no literal is a list of itself: `[a]` matches
     an `Int`, and `[a, *b]` is `typeMismatch` (`hl_*`). A literal is no list
     (`ka_*`). A range and a vector are lists without slices too (`ja_*`, `jc_*`).
     A tuple takes a list pattern of any length: with too few elements no case
     matches, and a name after `*` is `typeMismatch` (`ma_*`).
   - **`*a` in a list pattern** is a view of the elements that the others
     leave, a `Span`, made in the order of the elements even when the name is
     not used. The name cannot be assigned, but its elements can be changed
     when the subject can be, and those of an owned subject only read.
     `*var a` is a variable that holds the view, `*_` makes none, and
     `*ref a` is `escapingReference`. `*a as b` is a syntax error. In the
     sides of `|` the name needs `var` (`rest_*`). A pattern may stand after `*`,
     `[a, *[b, c]]`, and is matched with the view (`rn_*`).
   - **When elements are read.** The elements of a list, an array or a view are
     places. Those of a program's own type are made by its `__getitem__`, and a
     program can see when: where a test first looks at one or a name stands for it,
     from left to right, after `len` (`cg_*`). `_`, `S()` and `(_, _)` read
     nothing. What is read is kept until its last use, and what a failed case has
     read dies before the next case, the last first. `p | q` reads its elements
     again on each side, and they are gone after it, so a name in it for a new
     value is `uninitializedUse` (`da_*`). But `var a` in each side is one variable, which the side that reads the element
     fills (`chosen_elements*`). `p as a` reads once.
   - `var a` for such an element is the value itself, with no copy, but moves out of
     it when the case has an `if` (`ce_*`, `db_*`). `ref a` for one that is passed
     in registers is `escapingReference`, and a new tuple or `Optional` of such
     values can be looked at only once (`da_*`). A getter that returns a reference
     is called once for each part, and a name in `p | q` stands for the reference that its side got. The model asks for it
     once more there (`chosen_elements*`, `chosen_references*`, #1329).
   - After a name with `*`, `len` is asked again and the slice is made by
     `__getitem__` of a `Slice`, whose end is `None` when nothing follows (`cr_*`).
   - A tuple or list pattern may stand left of an assignment and in a
     `for` (`ds_*`). A list of another length raises there
     (`ds_list_wrong`).
3. **Coverage.** A `match` whose cases do not cover every value is only a
   warning. But the compiler takes it into account: when the cases cover
   every value and each body returns, the function needs no `return` after
   it, else that is `missingReturn`, and a variable that each case sets has
   a value after it (`ret_*`, `x_*`, `y_*`; `x_init`, and `sb_init_*` in the
   other folder). A case with an `if` does not count (`ret_guard_last`,
   `x_wild_guard_k`), but for a pattern that matches everything with
   `if True` (`ret_guard_true`, `x_wild_guard_t`). The others cover every
   value when:
   - one pattern **matches everything**: `_`, a name, or a tuple or struct
     pattern whose parts all do (`x_sb_irref`, `x_sb_empty`), or
   - the type is `Bool`, an enum, an `Optional` or a union, and **each of
     its cases** has a pattern whose own parts match everything. So
     `.some(True)`, `.some(False)` and `.none` do not cover an
     `Optional[Bool]` (`x_ob_split`, `ret_opt_nested`), or
   - the type is a tuple or struct built only from such types, down to its
     leaves, and each **combination** of cases has a pattern
     (`x_bb_*`, `x_be`, `x_ee`, `x_oo`, `x_uu`, `x_tt`, `y_sm`). An `Int`
     among the parts ends this, even with a name for it (`x_bi*`,
     `y_bstr`, `y_blist`, `y_bnone`). Up to 1,024 combinations are looked at,
     and 2,048 are not (`x_b10`, `y_b11`, `y_b12`, `y_b13`, `y_e7`).

   A case by `==` counts for `True` and `False`, not for an enum
   (`x_bool_eq`, `x_enum_dot_and_eq`). A list is covered only by a pattern
   for everything, not by `[*a]` (`x_li_all`, `x_li_star`, `ret_list*`), and
   an integer type never by its values (`x_u8_all`). `if case` and
   `while case` are never taken as covering, except by a pattern for
   everything (`ic_match_exh`, `ic_return_irref`).

## Errors

These errors belong to patterns. Those of the declarations are in
[enums](../enums/README.md#errors), and
[the classes](../../../docs/decisions/conformance-classes.md#patterns-and-types-with-cases)
says how the four new ones were chosen. The class is `invalidPattern` but for
the last rows.

| Error | The compiler's message | Probe |
| --- | --- | --- |
| an expression that is no pattern | expression is not a valid match pattern; use '==' to compare against its value | `p_expr` |
| another type's struct pattern | cannot match value of type 'Pt' against pattern type 'P' | `st_other_type` |
| a tuple of another length | cannot match value of 'Tuple[Int, Int]' of 2 elements against a pattern with 3 elements | `tu_arity` |
| a tuple pattern for another type | expected a tuple type to match against, got ... | `tu_nontuple` |
| a list pattern for another type | value of type 'String' does not conform to 'Sized' | `li_string` |
| two `*` in a list | multiple starred expressions in list pattern | `li_star_two` |
| fields by position | struct patterns do not support positional or unpacked arguments | `st_pos` |
| `{p}` with no name | initializer-list patterns require field names | `st_init_pos` |
| a value for a case with none | enum case 'none' has no associated value | `op_none_parens` |
| a case with no dot | enum case pattern must be written as 'Type.Case(...)' or '.Case(...)' | `op_bare` |
| `\|` with different names | or-pattern alternatives must bind the same names; ... | `p_or_names_diff` |
| `\|` with different types | or-pattern binding 'a' has incompatible types across alternatives | `p_or_names_types` |
| `\|` with `var` on one side | or-pattern binding 'a' must use the same 'var'/'ref' kind in each alternative | `p_or_names_conv` |
| no such field: `unknownAttribute` | 'z' is not a field of 'Pt' | `st_unknown_field` |
| a member that is no field: `unknownAttribute` | 'g' is not a stored field of 'S' | `st_method_field` |
| no such case: `unknownAttribute` | 'zz' is not a case of 'E' | `ic_and`, `op_Some` |
| a `guard` that goes on: `guardFallsThrough` | guard 'else' block must not fall through | `gd_fallthrough` |
| a field twice: none yet | keyword argument 'x' was already used; remove the duplicate | `st_dup_field` |
| a runtime value in `comptime match`: `valueAsType` | cannot use a dynamic value in 'match' subject | `cm_runtime` |
| a name returned as a reference that can change: none yet | cannot return reference with incompatible origin mutability: ... | `rs_ret_ref` in [match](../match/README.md) |

## Forms the parser rejects

A syntax error has no class, so these are not recorded.

| Form | The compiler's message |
| --- | --- |
| `match x:` with no `case`, or another statement first | 'match' statement must have at least one 'case' block |
| a `case` with no body | body must not be empty; ... |
| `else:` in a `match` | statement indentation must match the rest of the block, or unexpected token |
| `case` outside a `match`; `case :`; `match :` | unexpected token in expression |
| a variable named `match`, `case`, `guard` or `enum` | unexpected token in expression |
| `case p if:`, `case != 3:`, `case > 3:`, `case 1 \|:` | unexpected token in expression |
| `case mut a:`, `case imm a:` | expected ':' after case pattern |
| `case p as var a:`, `as _` | expected a name after 'as' |
| `if (case p = e):`, `b = case p = e`, `1 if case p = e else 2` | unexpected token in expression |
| `if case p == e:` | expected '=' after conditional pattern |
| `if case a, b = e, f:` | expected ':' after 'if' condition |
| `guard c:` with no `else`, or with `elif` | expected 'else' after guard condition |
| `guard` outside a function | 'guard' must be contained in a function |
| `var (1, b) = e`, `var .one(a) = e` | 'var' patterns are only valid on the left side of an assignment |

## Probes

`mt_*`: the `match` statement; `p_*`: the simple patterns; `st_*`, `tu_*`,
`li_*`, `op_*`: patterns of structs, tuples, lists and `Optional`; `ic_*`,
`wc_*`, `gd_*`: `if case`, `while case`, `guard`; `ds_*`: patterns in an
assignment or a `for` ([list-targets](../list-targets/README.md)); `cm_*`: `comptime match`; `unr_*`: cases that are
never reached; `rest_*`, `rn_*`, `cr_*`: a `*` in a list pattern; `cg_*`, `ce_*`,
`da_*`, `db_*`: the elements of a type whose getter prints; `ja_*`, `jc_*`, `ka_*`,
`ma_*`: list patterns for numbers, ranges, vectors and tuples; `rb_*`, `sb_*`,
`tb_*`, `ub_*`: members with no type before them. `ret_*`, `x_*` and `y_*` test coverage by a function that
returns only from its cases: in `x_*` and `y_*`, `b` stands for `Bool`, `e`
an enum, `o` an `Optional`, `u` a union, `t` a tuple, `s` a struct, `i` an
`Int`.

## Status

See [match](../match/README.md#status).
