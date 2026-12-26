# Feature: views of a String

Part of the feature "text methods, views of a String, t-strings and
characters" (#1820), whose first page is
[string-methods](../string-methods/README.md). This folder covers the type
`StringSpan`, how long a view is valid, what it may alias, and assignments
that read a view of their own target.

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was that a view of a text is what a view of a list is
([views](../views/README.md)): a small value that acts as a reference to the
content. The probes kept it.

1. **The type.** `StringSpan[o]` is a view of text with origin `o`.
   `StringSlice` is an older name for it. `StaticString` is
   `StringSpan[ImmStaticOrigin]`, the type of what never dies: a view of a
   literal, and a literal that is given this type (`span_named`, `ret_static`,
   `span_ctor*`). `StringSpan()` is `noMatchingInit`, `StaticString()` empty.
   In the text of `repr` and of a struct with parameters, `StaticString` has the
   name `StringSpan[{}, {}]` (`sp_repr_static`).
   The origin of a view of a `String` `s` is its *content*, `s["bytes"]`, which
   is apart from `s` itself as a list's elements are. A view of a view has the
   origin of the first.
2. **What converts to what**, where a type is expected:

   | from | to `String` | to `StringSpan` | to `StaticString` |
   | --- | --- | --- | --- |
   | literal | yes | yes | yes |
   | `StaticString` | yes | yes | yes |
   | `String` | | yes, a view of all of it | `typeMismatch` |
   | view of a `String` | `typeMismatch` | yes, same origin | no, see below |

   `String(v)` copies the text of a view (`iv_copy_out`). An assignment, an
   argument, a returned value and an element of a list follow the table
   (`span_to_string_*`, `span_param*`, `sp_list_string`). A literal has no
   origin in common with a view of a `String`, so it can't join a list of
   them: `typeMismatch` (`sp_list_infer`).
3. **A view is a value.** It copies implicitly, `v^` leaves it usable, and it
   can be stored in a variable, a list, a tuple, a field (`cp_implicit`,
   `store_*`, `list_mixed`). `ref v = s[byte=1:]` is `escapingReference`
   (`cp_ref_bind`). A new value must have the same origin.
   - Views of two texts fit in one list literal, or in the arms of a
     conditional expression, which joins their origins (`list_mixed`,
     `ternary_spans`). A view and a literal do not: `typeMismatch`
     (`list_mixed_lit`, `ternary_span_string`).
4. **Operators.** A view has `+`, `*`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `in`
   and a truth value, with any text on the other side, and the methods of
   `String` that change nothing. `+` and `*` give a new `String` (`span_ops`,
   `eq_origins`). It has no `+=`: `missingMethod` for a variable,
   `immutablePlace` for a call's result (`er_23` and `er_24` of
   `string-methods/`). `s += v` works when `v` is no view of `s`
   (`span_iadd_other`). A wrong type on the right is `typeMismatch` for `+` and
   `*` and `noMatchingMethod` for a comparison; on the left it is
   `noMatchingMethod` (`er_28` to `er_33` of `string-methods/`).
5. **`repr` and `print`.** `print(v)` prints the text, `repr(v)` as `repr` of
   a `String`; a list of views prints as a list of texts, without quotes
   (`sp_repr`, `t-strings/sp_print_list`).
6. **Lifetime.** A use of a view, or of a value that holds it, is a use of the
   text. The text lives until the last one, a temporary too: `var t =
   (a + "b ").strip()` is fine (`temp_*`).
7. **Invalidation.** Whatever changes the text makes every view of it
   invalid, and a later use is `invalidatedReference`: an assignment, `+=`,
   `append`, `write`, `reserve_bytes`, a pass to a `mut` parameter, whatever
   the callee does (`iv_*`, `sc_reserve`, `sc_cmp_after_mut`). Moving the text
   away makes the next use `uninitializedUse` (`iv_move`).
   - A view of `l[0]` is invalid after a change of `l[1]` or of `l`; a view of
     `p.a` is valid after a change of `p.b` (`iv_list_elem*`, `iv_field*`).
   - A new value makes the variable valid again (`iv_refresh`).
   - A number, or a copy, is free: the position from `find`, `byte_length()`,
     `String(v)`, `Int(v)` (`iv_find`, `sc_len_after_mut`, `sc_int_after_mut`).
   - A loop over `s.split()`, or over the characters of `s`, uses its views at
     the head of each round. So a change of `s` in the body is rejected, even
     if the body never uses the variable (`iv_loop*`).
   - `var f = first(s)`, with `def first(s: StringSpan) ->
     StringSpan[s.origin]`, is a view of `s` too (`sc_ret_first*`).
8. **Aliasing in one call.** A view reads its text, so a `mut` argument beside
   a view of it is `argumentExclusivity`, as is `s += s[byte=1:2]` (`ex_*`,
   `sc_field_split`). Any number of views and reads together is fine
   (`ex_two`).
9. **`s = f(...)`.** The call builds its result in `s` itself, so `s` is a
   `mut` argument of the call in all but name. A view of the content of `s`
   among the arguments is then `argumentExclusivity`:

   ```mojo
   s = String(s.strip())      # rejected
   s = s[byte=1:] + "x"       # rejected
   s = "-".join(s.split())    # rejected
   ```

   - It counts an argument that becomes a view on the way in: `s = f(s)` with
     a parameter `StringSpan` (`as_7`).
   - It is accepted when the result is built elsewhere and then moved:
     - an argument is `s` as a whole, for a `read` parameter: `s = f(s)`,
       `s = s + s.strip()`, `s = s.replace(s[byte=1:2], "q")` (`as_8`,
       `as_10`, `at_1` to `at_3`, `at_8`, `at_11`);
     - the call can raise (`at_19`);
     - the view is an argument of a nested call, whose result is a value of
       its own: `s = String(s.strip()).upper()` (`as_22` to `as_25`). In
       `s = s.strip().upper()` the view is the receiver of the call that
       builds `s`, so that is rejected (`as_4`);
     - the value isn't a call: a conditional expression, a literal or a
       transfer (`at_14`, `at_23`, `as_16`).
   - The target can be any place: `p.a = String(p.a.strip())`,
     `l[0] = String(l[0].strip())` (`as_17`, `as_19`, `at_15`, `at_16`). Other
     fields are apart, other elements of a list are not (`as_18`, `as_19`).
   - The type does not matter: `x = List(x[1:])` and `x = g(y, x[0])`, with a
     `ref` parameter, are rejected for a list `x` (`sc_list_*`, `at_5`,
     `at_7`), and `x = g(x, x[0])` is accepted (`at_6`). A value that isn't
     built in place, such as an `Int`, is fine (`as_15`).

   This is the settled rule for a value built in place, applied to views.
   The way out is a variable: `var t = String(s.strip())`, then `s = t^`
   (`as_26`, `sc_strip_upper`).
10. **A method as a value.** A method with one form is
    `unsupportedBoundMethod`, one with several (`split`, `__getitem__`,
    `__eq__`) `ambiguousCall`, and an unknown one `unknownAttribute`
    (`bs_*`). A `StaticString` has the same (`static_*`).
11. **Overloads.** A parameter that takes the argument without a conversion
    wins: a `String` chooses `String` over `StringSpan`, and a view the
    reverse. A literal chooses `String` over both (`sc_overload*`).

## Rejections with no class

These programs are left out of the probes, as their diagnostic has no class:

| program | first error |
| --- | --- |
| `v = t.strip()`, `v = "cd"`, with `v` a view of `s` | "invalid call to '\_\_init\_\_': lacking evidence to prove correctness" |
| a `StaticString` from a view of a `String` | the same |
| `var v: StaticString = "abc"[byte=1:]`, a view of a temporary | the same |
| `return s.strip()` where the type is `StringSpan[origin_of(s)]` | the same |

The last one is accepted with a parameter `s: StringSpan` and the type
`StringSpan[s.origin]` (`ret_span2`).

## How it was checked

`mix_*` are 28 random functions over two texts, views of them and
t-strings, half of them rejected. A Python version of points 6 to 9 said for
each what it prints or its class before it ran. It was right for 360 further
accepted and 120 further rejected functions.
