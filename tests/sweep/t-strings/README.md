# Feature: t-strings

Part of the feature "text methods, views of a String, t-strings and
characters" (#1820), whose first page is
[string-methods](../string-methods/README.md). This folder covers `t"..."`:
its text, its type, when its parts are read and how long they live.

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was that `t"a {x}"` is a `String` built on the spot, as Python's
`f"a {x}"` is. The probes broke it: a t-string is a value of a type of its
own, which holds *references* to its parts and becomes text only when it is
written.

1. **The text.** `{e}` is a hole with the expression `e`; `{{` and `}}` are
   braces.
   - A hole may hold any expression: texts with the same quotes, other
     t-strings, braces of its own after a space, `:` and `!` inside a text,
     conditional expressions, `:=`, line breaks and comments (`ts_nested*`,
     `ts_strlit_in`, `tx_dict_in*`, `tx_colon_str`, `tx_nl_in`,
     `tx_comment_in`).
   - Escapes work as in other literals, but an unknown one is no error: it is
     the character after the backslash (`ts_escape_unknown`); `rt` and `tr` are raw, and the letters
     may be capitals (`ts_escape`, `ts_raw`, `tx_rawbrace`). `t"""` spans
     lines (`ts_triple`).
   - T-strings side by side join into one, over lines too (`ts_adjacent`,
     `tx_adjacent_nl*`). There may be 255 bytes of text between two holes
     (`tx_long*`).
2. **The type** is `TString[...]`, whose parameters include the origins of its
   parts and one of a temporary of its own. So no two t-strings have the same
   type: a list, a conditional expression or an assignment that
   needs one type for two is `typeMismatch`, with equal texts too (`ts_type*`,
   `ts_list`, `tx_list_diff`, `tx_ternary*`, `tb_20` to `tb_22`).
3. **It is no `String`.** It converts to none by itself: `var s: String =
   t"..."`, an argument, a returned value and a `StringSpan` parameter are
   `typeMismatch` (`ts_implicit_string`, `ts_arg_string`, `ts_return_t`,
   `tx_find`, `tx_end`). It has no operators, no truth value, no text methods,
   no length, no loop and no subscript (`ts_concat`, `ts_eq`, `ts_bool`,
   `ts_method`, `tx_len`, `tx_iter`, `tx_index*`).
   - It is `Writable`, so it goes wherever such a value goes: `print`,
     also to an output or a file (`ts_out*`), `String(t"...")`, `writer.write`, `format`, `Error(t"...")`, a
     parameter `Some[Writable]`, and a hole of another t-string
     (`tx_write_to`, `tx_generic`, `tx_format`, `tx_error_raise`, `tb_29`).
     `raise t"..."` raises an `Error` with its text (`tx_raise_t`).
     `repr` of it is `TString()`, whatever it holds (`tb_27`).
   - It moves but does not copy: `var n = m` is `implicitCopy` (`tb_23`,
     `tb_24`). `ref m = t"..."` is `escapingReference` (`tb_26`). It fits in a
     tuple, an `Optional` and a list of one (`tx_tuple`,
     `tx_optional`, `ts_list_same`).
   - The name `TString` must be imported from `std.format.tstring`
     (`tx_annot*`, `tx_param_t`). It stands for the type of any t-string: of a parameter, as `Some[...]` of
     a trait does, and of a variable. A `String` or a literal given for it is `typeMismatch`
     (`named_*`).
4. **A hole holds a reference**, as a `read` parameter does. When the t-string
   is made, its holes are evaluated from left to right, once:
   - A place (a variable, a field, an element) is *borrowed*, and read each
     time the t-string is written. So a later change shows:

     ```mojo
     var x = 3
     var t = t"{x}"
     x = 4
     print(t)    # 4
     ```

     (`ts_var_mut_between`, `ts_var_ref_string`, `tb_11`, `tb_12`, `ty_17`).
     This holds in one statement too: `t"{n} {chg(n)}"` prints the changed
     `n` (`or_7`, `or_9`).
   - Any other value, such as the result of a call or of `x + 1`, is computed
     then and kept in a temporary (`ts_order`, `ts_owner_var`, `or_10`).
   - `t"{x^}"` transfers nothing: `x` is still usable (`tx_xfer_in*`, `ty_2`,
     `ty_4`).
   - A hole's value must be `Writable`; another is `noMatchingInit`, as are
     `None` and a function (`ts_notwritable`, `ts_none`, `tx_fn`).
5. **Lifetime.** A use of the t-string is a use of every place in it. The
   temporaries live until its last use, then die in reverse order, before
   what the statement does next (`ts_writable`, `ty_5b`, `ty_8`, `ty_9`). A
   t-string never used is dropped at once, and still evaluates its holes
   (`tx_discard`, `ty_8`). `write_to` of a part runs each time the t-string
   is written (`ty_11`).
   - What holds the t-string, a tuple, a list, an array, an `Optional` or an argument, is used as the t-string
     is: later changes show in it, and a use of it is a use of every place
     (`held_*`). The temporaries die after what holds the t-string.
   - A view of a text in a hole is the text that it shows when the t-string is
     made: `t"{s.strip()}"` stays valid after a change of `s`, and shows the
     old text (`held_*view*`).
   - `repr` of what holds a t-string has `TString()` for it, and
     `TString[{}, {}, {}, {}]` for its type. A list of t-strings has none, since `repr` and `print` copy the elements of
     a list: `violatedConstraint` (`held_*repr*`).
6. **Changes and aliasing** follow the rule of a reference
   ([views](../views/README.md), points 7 and 8), as the t-string is one to
   each place.
   - An assignment to the place itself is fine, and shows. A change of a list
     makes a t-string with one of its elements invalid
     (`invalidatedReference`), while a store into the element does not
     (`tb_8` to `tb_10`). Moving the place away is `uninitializedUse`
     (`tb_5`).
   - Beside a `mut` argument for the same place it is `argumentExclusivity`
     (`tb_13`, `tb_14`), and beside a transfer of it too
     (`sc_ts_transfer_beside*`, `ty_6`).
   - `s = String(t"<{s}>")` is accepted, by point 9 of
     [string-spans](../string-spans/README.md), as `s` as a whole is among the
     arguments (`as_20`, `sc_ts_string_of_self`).
7. **Errors** in the holes are reported in the order of the text (`er_4`,
   `er_5`), a hole that isn't `Writable` after those. A hole that can raise
   needs a place that can: `raisingCall` (`ts_raise*`).

## Rejections with no class

These programs are left out of the probes, as their diagnostic has no class:

| program | what the compiler says |
| --- | --- |
| `{x!r}`, `{x:>4}`, `{x=}`, `{}`, `{1, 2}`, `{x = 3}`, `{*xs}`, `{return}`, `t"{x"` | a syntax error: a hole holds one expression and nothing else (#1600) |
| `raise t"{x}"` in the body of a `try` | the error's type is the t-string's, not `Error`, and its origins aren't in scope in the `except` |
| `t"{Int}"` | a type is no value |
| `"a" t"b{x}"` | a syntax error: a literal and a t-string do not join |
| more than 255 bytes of text between two holes | "constraint failed" when the function is instantiated; a function never called is accepted |
| `comptime M = t"{3}"`, then `print(M)` | the value cannot be used at run time |

## Compiler bugs

These programs are left out of the probes.

- **A change of a viewed text or list isn't noticed.** The t-string keeps `l`
  alive in `var m = t"{l[0:1]}"` (`ub_*`), but `l` can be changed or replaced,
  and `print(m)` then reads destroyed elements. The same
  goes for `t"{s[byte=0:2]}"`, a variable that holds a view, and a list of
  views, beside a `mut` argument or in `s = String(t"{s.strip()}")` too. By
  points 5 and 6 the later use is `invalidatedReference`, and the last two
  `argumentExclusivity`, as they are for the view without the t-string.
  The draft of a report is in
  [issue-1820-t-string-view.json](../../../docs/conformance/compiler-bugs/issue-1820-t-string-view.json).
- **A t-string in another one** (found 2026-12-23). `print(t"[{t}]")`, where the
  variable `t` holds `t"{y}"`, prints garbage for `y` when `y` is assigned
  later and `t` is written once more. With `-O0` it is right. The draft is in
  [issue-1820-t-string-nested.json](../../../docs/conformance/compiler-bugs/issue-1820-t-string-nested.json).
- **A lone `}`** in the text, `t"x}"`, should be a syntax error. The compiler
  accepts it in a function that is never called, and otherwise fails to
  instantiate the function. The draft is in
  [issue-1820-t-string-brace.json](../../../docs/conformance/compiler-bugs/issue-1820-t-string-brace.json).
