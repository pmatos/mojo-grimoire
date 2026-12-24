# Feature: what the syntax accepts

A feature of the rule loop (#1600)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The rule says which program texts the compiler reads, how it cuts them into
lines, blocks and statements, and which error it reports first when a text
has several. A name in backticks with an underscore is a probe, here or,
with `syntax_prose_` before it, in `tests/parse/`
([Probes](#probes)).

It covers functions, structs, traits, `comptime`, imports, and the
statements and expressions the other features use. Of `enum`,
`union`, `match`, `guard`, `with`, `lambda` and function types it has only the
words and the order of errors.

## The rule: lines and blocks

1. **Characters.** A line ends at a line feed, a carriage return, or both.
   Form feeds and vertical tabs also start a new line (`in_ff`, `in_vt_mid`,
   `in_cr`). Blank lines and comment lines count for nothing. A NUL outside
   a string is ignored (`in_nul`). A byte order mark, a no-break space, `$`,
   `?`, `!` and any other non-ASCII character are errors outside strings,
   comments and backticks. A tab is one column. A line whose leading
   whitespace neither starts with that of the line before, nor starts it,
   mixes tabs and spaces, an error also inside brackets (`in_mix_same`,
   `in_tab_paren`). A `\` at the end of a line, spaces after it allowed,
   joins the next line whatever its column; before anything else, a comment
   included, it is an error (`li_bs_stmt_left`, `li_bs_comment`).

2. **Where a statement goes on.** There is no rule that brackets join
   lines. What counts is what the parser still needs:

   - Where something is still **needed** (an operand after an operator,
     after `(`, `[`, `:`, `in`, `not`, `.`, `if` or `else`, or the closing
     bracket), it may stand on any later line at any column
     (`li_op_end_left`, `li_paren_left`, `nl_for_in`, `ma_tern_else_same`,
     `nl_list_close`).
   - A token that could **continue** what is already complete (an infix
     operator, `:=`, `.name`, `(`, `[`, `^`, `=`, `if`, `raises`, `->`) does
     so only on a line deeper than the statement's first line
     (`li_deeper_plus` against `li_same_plus`, `li_deeper_call` against
     `li_same_call`). A `,` in brackets, the `:` of an annotation or a
     header, the `,` of `assert`, and `;` are read at any column
     (`nl_list_comma`, `nl_ann_same`, `li_if_colon_same`, `os_while_semi_same`),
     but not the `:` of a `def` or `struct` (`in_def_colon_same`).
   - Inside the brackets of a call, a subscript, a signature or `{}`, every
     token may continue at any column (`ex_paren_nl_call_same`,
     `nl_brace_el`). The parentheses of a group or tuple, a list display,
     `type_of(…)` and `comptime(…)` keep the rule of the statement around
     them: in `(1` and then `+ 2)` at the statement's column, the `+` is an
     error (`ex_paren_nl`, `ma_comptime_paren_stmt`), and so is an
     element after a `,` there (`nl_list_el`, `nl_paren_el`). Inside a call,
     the same text is fine (`ma_list_in_call`).
   - A comma at the end of a line ends a tuple without parentheses unless
     the next line is deeper (`ma_comma_end_same`, `ma_comma_end_deeper`).

   Some tokens must stand on the line of the token before: the value after
   `=` or `+=`, unless its line is deeper (`li_eq_end_same`), the name of a
   `def`, `struct`, field or `comptime` constant (`i1206_name_next`,
   `fi_name_next`; a local `var` may be followed by its name on the next
   line, `va_name_next`), the `[` of a declaration, the `(` right after a
   function's name (`dh_paren_deep`; after its `]` a deeper `(` is fine,
   `dh_paren_deep2`), the type after `raises`, and the parts of an import.

3. **Blocks.** After a header's `:`, statements on the next lines form a
   block. The first one sets the column, deeper than the header's, and all
   others stand at it. The top level is such a block too, and its first
   line may be indented (`in_first_line`). A block with no statement is an
   error only if some token follows it in the file: at the end of the file,
   `def f():`, `if c:`, `else:` and the like may have no body
   (`em_def_eof`, `em_if_eof`, `br_empty_body`).

4. **One-line bodies.** A body on the header's line is a list of simple
   statements joined by `;`; `if`, `for`, `while`, `try` and declarations
   must have their own line. None of its statements goes on to the next
   line, however deep (`oc_nest_4`, `oc_while_5`); only a `;` does.

   What follows such a body, on the same line or on deeper lines, is
   **dropped without an error** after `if`, `elif`, `else`, `comptime if`,
   `try`, `except` and a nested `def`. `if c: print(1) print(2)` never
   prints `2`; `if c: r = a b` stores `a`; `if c: print(1) else: print(2)`
   on one line has no `else` (`sl_if`, `sl_forgot_op`, `sl_else_same_line_f`,
   `sl_try`, `sl_def`, `mb_if_junk`). After `while`, `for`, their `else`,
   `finally`, a top-level `def`, a method and a one-line struct, the same
   text is an error (`sl_while`, `sl_finally`, `sl_top_def`,
   `mb_def_top_deeper`). This is the likely compiler bug D-0024, which was
   recorded for `if` and deeper lines only.

## The rule: declarations

5. **File scope.** A file holds imports, `comptime` constants, `pass`,
   `...`, `def`, `async def`, `struct` and `trait`. The first four may be
   joined by `;`. Any other statement is first read, then refused at its
   first line (`i1206_return`, `i1206_paren`). Imports stand at file scope or
   directly in a function's body, not in a nested block or a struct
   (`sd_local_import`, `sd_import`). `from m import (a, b,)` may end in a
   comma, `import a,` and `from m import a,` may not.

6. **Docstrings.** A docstring is one string (adjacent strings join) alone
   on its line. It need not stand at its block's column:

   - a module's: the first token of the file, at any column (`ds_mod_1`);
   - a struct's or trait's: the first line of the body, or after the `:`,
     at any column right of `struct` (`ds_struct_3_5`);
   - a field's or a `comptime` member's: the line after it, right of
     `struct` and not right of the field (`ds_field_3`, `ds_field_7`); in a
     one-line struct, any column right of `struct`;
   - a function's or method's: like a struct's, right of its `def`; the
     line after it sets the body's column (`ds_fun_3_5`, `i1007_deeper`);
   - a `comptime` constant's: the string after it, on its line or the next.

   There is one each, none after `pass`, a method or a `;`. A body with
   only a docstring is empty (point 3). In any other block, a string alone
   on its line is a statement (`dt_string_body`).

7. **Signatures.** Commas may end every list, and no item may be missing.
   A parameter has a name and a type, except `self`; `name: T = e` gives a
   default. `/`, `*` and `//` stand as the reference says. After `)` come
   `raises` with an optional type, `->` and a type, `where` and a
   condition, then `:`, in that order. A struct's member is `var x: T` with
   one name and no value, a `def`, a `comptime` constant, `pass` or `...`; a
   trait's is the same without `var`, and `comptime N: T` needs no value.
   A decorator has its own line, blank lines may follow it, and it stands
   before a `def` or a `struct`. A method of a trait whose whole body is
   `...` has no body; elsewhere, `...` is a statement, so a function that
   returns a value and ends there is `missingReturn` (`sd_fun_ellipsis_ret`).
   So it is in a trait's method with a statement before the `...`, in
   [traits](../traits/README.md) as `c_statement_before_ellipsis.mojo.held`:
   the model takes the `...` for a missing body and prints it as such, so
   the repository's round-trip check cannot hold the program yet.

## The rule: statements and expressions

8. **Assignments.** A statement is a chain `P = P = … = e`, read from the
   right, where `=` may be `+=` and its like, and `P` is a pattern: an
   expression, `var` or `ref` with a name, or a tuple of these. `var a = b =
   3` declares only `a`. Each `P` may have a type, `P: T`. For a place that
   already exists, `T` must be a type and **does not change what is
   stored**: with an `Int` `x`, `x: String = 5` stores 5, and `x: Int8 = 300`
   stores 300 (`i897_other_type`, `an_narrow`). Only a value whose parts take
   their type from where it stands, a list literal, a tuple or a conditional,
   is made as a `T` first, which must then fit the place (`ct_l_int`). With no
   value, `x: T` needs a `T` that is a type and a place that is mutable.
   For `_: T = e`, the value must convert to `T`. A link of a chain reads the
   place it stores from: `a = b = e` is `b = e` and then `a = b`, with the
   copy or the move at last use that `a = b` makes (`ch_k0`). A link with
   `+=` gives `None` to the one before it. A `ref` in a chain needs a `ref`
   after it. `x := e` stores into an existing variable, binds loosest, and is
   not read in a subscript (`st_walrus_sub`).

9. **Loops and branches.** `else` may follow a `while` or `for`, at its
   column, and runs unless a `break` ends the loop (`i1376_while`). The
   target of a `for` is a name, which is always a new variable, `var` or
   `ref` with a name, `_`, a tuple of targets with no trailing comma, or
   an existing place such as `xs[0]` (`i1379_element`). The iterable is an
   expression, not a bare tuple.

10. **Expressions.** The precedences are the reference's. `not` may start
    any operand, and takes the comparison after it (`pr_pow_not`). A
    subscript takes several indices, keywords, slices, a trailing comma, or
    nothing (`i1386_grid`, `i1386_trailing`). `x^` is a transfer unless the
    next token could start an operand: a name, a literal, an opening
    bracket, `-`, `+`, `~` or `not`, which make it an exclusive or
    (`pr_xfer_minus`, `ma_trans_eol_deeper`). A constant has
    no place, so its transfer is an error (`co_*`). Constants are the
    literals and `None`; a number operator on constants, but not `and` and
    `or`; `+` on two texts, but no other operator on one; and an integer
    constant converted to a number type, but no other number. Of a converted
    number `//`, `%` and `**` are none, nor is `**` of a float literal.
    So `x^ * 2` and `x^ == 3` are
    errors. `var x` and `ref x` are read wherever an operand may stand, and
    between two operands as an operator that means nothing, so a missing
    `)` before a line with `var` is reported at that line (`va_call_2`).
    `type_of(e)` is a type wherever one is needed; `e` is any expression,
    checked and not run, with the names in scope there, moved or
    uninitialized variables included (`ty_type_of_shadow`, `i1509_range`).

11. **Names and literals.** A name in backticks is that name, reserved or
    not (`id_backtick_plain`). Beyond the words of the
    [table](../../../docs/decisions/conformance-parse-rejections.md),
    `guard`, `enum` and `union` are reserved, and `type_of`, `origin_of` and
    `conforms_to` need a `(`. `where`, `raises`, `mut`, `out`, `read`,
    `owned`, `alias`, `let` and the like are free. `1.`, `.5` and `1_0.5e1_0`
    are numbers, `1._5` and `1.__add__` are not. The prefixes of a string
    are `r`, `t` and `rt` in either case. Adjacent strings join, except
    with a `t` string. `{e}` in a `t` string holds one expression, with no
    format, conversion or `=`.

## The rule: which error comes first

12. The compiler reports one error for each statement and goes on, in this
    order. The first line below that finds an error gives the first error.

    1. The whole file, from top to bottom: characters, strings, numbers and
       mixed indentation; everything at file scope that is not a
       declaration; a statement or a declaration on the line of a decorator
       (`syntax_prose_or_deco_same_line`), and a decorator with a deeper line
       under it or a line further left (`syntax_prose_or_deco_then_field`,
       `syntax_prose_or_indent_first_decorator`); a declaration without a name, a `comptime` without a
       `=`; and imports, a missing module included.
    2. The declarations from top to bottom, **syntax and types together**.
       A free function: its signature, then its body, statement by
       statement. A struct or trait: its header, the syntax of all members,
       then the signatures of its initializers (`or_init_before_field`), then
       its fields. A `comptime` constant. What follows a
       complete field or constant of a type on its line is an error of the
       next step (`or_field_junk_two`, `or_const_junk_used`). A trait with a
       field is an error at its header (`or_trait_field_type`).
    3. Methods and `comptime` members, from top to bottom, those of all
       structs after all free functions.
    4. Whether each struct has what its traits require
       (`syntax_prose_or_trait_missing_method`).
    5. What needs a whole function: initialization, lifetimes and the
       missing return.

    So a type error comes before a syntax error of a later statement
    (`jo_fbody__fbody_qs`), and a file-scope error comes before both. When a
    body uses a function or struct declared further down, its signature or
    fields are read at that use (`ko_call_badsig_after`), and their errors
    come then; its body waits for its turn (`ko_call_badbody`).

    In a statement, the syntax comes before the types. What follows a complete
    statement on its line is an error after it: in `nosuch y` the unknown
    `nosuch` comes first (`or_junk_*`). A chain of `if`,
    `elif` and `else` is read in two passes: first all conditions, stepping
    over the bodies, and the `:` of the `else` (`syntax_prose_or_chain_else_colon`),
    then each condition's type and its body in turn
    (`ic_c1y_b1e`, `ic_b1y_c1e`). So is a `match`: its
    subject is checked (`or_match_subject`), the heads of its cases are read, then
    each case is checked in turn (`or_match_body_then_pattern`).
    `while`, `for`, `try`, `guard`, `with` and its managers are read in order.

    A type with cases stands in the order as a struct. What follows a complete
    case is an error of its members (`syntax_prose_or_union_cases_first`).

    A line whose indentation matches no block is an error in its turn: in a
    body, that of the statement that would stand there
    (`syntax_prose_or_indent_function_used`); between the members of a type,
    that of the syntax of its members (`syntax_prose_or_indent_before_body`,
    `syntax_prose_or_indent_before_field_type`); after a function at file scope,
    that of its body (`or_indent_signature_first`).

13. **The line.** An error is reported at the token that does not fit.
    When something is missing and the next token starts a line, it is
    reported at the end of the line before instead: `print(1` with no `)`
    at its own line (`i1207_open`). A list's `]`, the `(` of `comptime(` and
    an operand that is missing are reported at the next token, wherever it
    is (`br_open_list`). An empty body is reported at its header, or its
    docstring.

    A name that stands on the line after its `def`, `struct`, `trait`,
    `comptime` or a field's `var` is reported where it stands. A keyword there
    is no name after `struct`, `trait` and `var`, so the name is missing on
    the line before (`ly_struct_nl_var` against `ly_struct_nl_self`). After
    `def` any word counts as the name (`ly_def_nl_var`).

The model differs in point 12 where a constant of a type ends in an operator
(`or_const_bad_value`): it takes the error, which is reported at the next token,
for one of the next declaration. In a program of several files a declaration
of another file is read where it is needed
([modules-order](../modules-order/README.md)), and its syntax errors come then.

## Errors with no class yet

These rejections are not syntax errors to the compiler, and have no class
in `tests/conformance/diagnostics.json`, so the probes record no class.
The model's change needs a ruling for each: an assignment to an undeclared
name (`i897_undeclared`), a repeated or misplaced marker or default in a
signature (`df_two_star`, `df_default_order`), a keyword argument given
twice (`ex_call_kw_dup`), an unknown or misplaced decorator
(`df_deco_unknown`) and the wrong number of arguments of `type_of` (`ty_type_of_two`).

## Tested by prediction

A predictor written from this rule reads a program and says whether it has
a syntax error and at which line. It agrees with the compiler on the
exploratory programs, about 2,050, except for those with left-out features
and seven others, about the names `Self` and `__functions_in_module`,
decorators' arguments, `async x`, and `var` inside a type. Then twelve working programs
of 15 to 30 lines were each broken at random, once or twice: a token
deleted, doubled, swapped, replaced or inserted, a line split, joined,
moved, dropped or indented. Four rounds of new programs were predicted,
with the misses of each round fixed before the next:

| Round | Programs | Wrong |
|---|---|---|
| 1 | 240 | 5 |
| 2 | 300 | 7 |
| 3 | 480 | 8 |
| 4 | 400 | 2 |

Two of the 1,420 are left, with an error in a
declaration that an earlier body uses. When the compiler's first error was one
of types, the predicted one was looked for among its later errors.

Points 8 to 10 say what a program does as well as what is read. Only
hand-written probes test that part.

## Probes

`NAME.cases.json` holds whole programs, grouped by subject. The names tell
the origin: `iNNNN_*` are the examples of the issues folded into this
feature. A rejection while parsing has no place here, because the suite
does not compare a syntax error's line. Those programs are in
`tests/parse/syntax_N.cases.json`, which records the line of the
compiler's first error; `excused` marks those for which the model reports
another line. When the model accepts such a program, or rejects it for its
types, the program stays here with no class.

## Status

Steps 1 to 3 of the loop are done, with 1338 probes here and 563 in
`tests/parse/`, all recorded. Step 4, the model, comes in three parts:

- Lines and blocks (points 1 to 6 and 13, `Parse/Layout.lean`, and the first
  part of point 12, `Parse/FileScope.lean`) are done.
- Chains of assignments and types on assignments (`Parse/Assignment.lean`),
  `type_of` (`Comptime/TypeOf.lean`) and the other forms of points 7 to 11 are
  done, but for a pattern, an element or `_` as the value of a chain
  (`as_c_tuple`, `as_c_setitem`, `as_an_disc`), a method of a literal number or of an operator's
  result (`rs_ti_1`, `rs_h2`) and the type of a literal number (`to_y3`).
- The order of point 12, where a type error can come before a syntax error
  (`Parse/Pieces.lean`, `Parse/Cut.lean`, `Parse/FirstError.lean`), is done, but for `or_const_bad_value` and `or_for_iter_body` (a
  loop over an unknown name is outside the subset). The model takes each syntax
  error for a name that nothing declares, at its place, and reports the first
  error that this program has. Of 8,000 random programs
  with two or three errors, compiler and model agree on 7,974. Most of
  the others have a nested function whose name is on the next line (#937). Of 4,210 programs of the test suite that were broken at
  random, once or twice, compiler and model agree on 4,051, on the line of a
  syntax error or on the class of another. The second half of them, 2,099, was
  compared only when the model was written: 2,006 agreed at once. Of 864 random
  programs of two or three files, all but 5 agree.

The model disagrees with 179 of the probes here, listed in `behind.json`, and
reports another line for 14 of those in `tests/parse/`, marked `excused`.
Many need features that are modelled elsewhere, such as closures (#937). The model never copies
point 4's dropped text, which D-0024 rules a compiler bug.

`ternary_getter` (a conditional expression) and `in_list_literal` (`in`)
were found in the review of #1582.
