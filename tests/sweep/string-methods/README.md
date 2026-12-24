# Feature: text methods, views of a String, t-strings and characters

A feature of the rule loop (#1820)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what
programs do with text beyond the `String` that the model has (#238). It has
six folders, each with its part of the rule:

- this one: what the methods and the subscripts of a text compute;
- [string-spans](../string-spans/README.md): the views that they give, their
  lifetime, and assignments such as `s = String(s.strip())`;
- [t-strings](../t-strings/README.md): `t"..."`;
- [characters](../characters/README.md): loops over characters, `Codepoint`,
  `ord`, `chr`, `ascii`, and numbers read from text;
- [text-iterators](../text-iterators/README.md): the iterators behind those
  loops as values, and lists of views;
- [text-views](../text-views/README.md): what a program does with a view, and
  `StaticString`s as keys;
- [text-bytes](../text-bytes/README.md): texts made from bytes, and pointers to
  the bytes of a text.

It combines with settled rules: the steps of an operation
([operand-order](../operand-order/README.md), #1582), views
([views](../views/README.md), #1225), raising
([raising](../raising/README.md), #1593) and tuples and `Optional`
([optional](../optional/README.md), #1332).

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was that each method does what Python's method of that name does,
counted in bytes. The probes kept it, except for the bounds and the sets of
whitespace below.

A *text* is a `String`, a view of one (`StringSpan`) or a literal. All three
have these methods, except where the rule says so, and give the same results.
A position is always a number of bytes, except with `codepoint=` and
`grapheme=`.

1. **`find(sub, start=0)` and `rfind(sub, start=0)`** give an `Optional[Int]`
   with the byte position of the first or the last occurrence that begins at
   `start` or later.
   - A negative `start` counts from the end, and stops at 0. A `start` past
     the end gives an empty `Optional` (`find_neg`, `find_past`).
   - An empty `sub` is found at `start` by `find`, and at the end by `rfind`
     (`find_basic`, `find_empty_recv`).
   - `start` need not be where a character begins (`find_utf8`).
   - The result isn't an `Int`: `s.find("=") == -1` compares an `Optional`,
     and is false, and `>= 0` is `missingMethod` (`sp_find_cmp*`).
   - A literal's own `find` takes a `StaticString` only, so a `String`
     argument is `typeMismatch` (`find_lit_string_arg`).
2. **`sub in s`** is true when `find` finds it. Any other type on the left is
   `typeMismatch` (`contains*`).
3. **`split(sep)` and `split(sep, maxsplit)`** give a `List` of views of the
   text between the occurrences of `sep`, found from the left without
   overlap. There is always one more piece than separators, empty ones
   included (`split_basic`, `split_multi`).
   - At most `maxsplit` separators are used, and the last piece is the rest.
     -1 is no limit; less than -1 fails at run time (`max_*`).
   - An empty `sep` splits around every codepoint, and gives an empty piece
     at each end (`split_empty_sep`, `split_empty_empty`). See "Compiler bugs"
     for `maxsplit`.
4. **`split()`, `split(maxsplit=n)`** split at runs of whitespace and give no
   empty piece. The whitespace before the first piece is skipped. Once `n`
   splits are made, the rest is one piece, without the whitespace before it
   and with that at its end (`split_ws*`). `sep=None` says the same, by
   keyword only: `split(None)` is `noMatchingMethod` (`split_kw`,
   `split_posn_none`).
   - Whitespace here is the space, `\t`, `\n`, `\r`, `\v`, `\f`, `\x1c`,
     `\x1d`, `\x1e`, U+0085, U+2028 and U+2029. It leaves out U+00A0, U+3000
     and `\x1f`, which Python counts (`split_ws_kinds`).
5. **`splitlines(keepends=False)`** cuts after `\n`, `\r`, `\r\n`, `\v`,
   `\f`, `\x1c`, `\x1d`, `\x1e`, U+0085, U+2028 and U+2029. An end of line at
   the end of the text begins no new line, and the empty text has no lines
   (`splitlines*`). A literal has no `splitlines` (`unknownAttribute`).
6. **`strip()`, `lstrip()`, `rstrip()`** remove whitespace, but only the ASCII
   part of the list above, so `split()` skips U+0085 and `strip()` keeps it
   (`strip_kinds`). With an argument they remove any codepoint that occurs in
   it, in any order; the empty argument removes nothing (`strip_chars`,
   `strip_utf8`).
7. **`removeprefix(p)`, `removesuffix(p)`** remove `p` once when it is there.
   The argument can't be given by keyword (`arityMismatch`), and a literal
   has neither method (`removeprefix*`).
8. **`startswith`, `endswith`, `count`, `replace`, `upper`, `lower`** are as
   `String` has them ([string-members](../string-members/README.md)), on a
   view too (`startswith_ranges`, `sp_eq_kw`).
   **`is_ascii_whitespace()`** uses the full list of point 4 and is false for
   the empty text; **`is_ascii_printable()`** wants every byte from 32 to 126
   and is true for the empty text (`is_space`, `is_print`).
9. **What they give.** `split` gives `List[StringSpan[o]]`; `strip`,
   `removeprefix` and a subscript give `StringSpan[o]`. `o` is the content of
   the text, printed `s["bytes"]`, and the static origin for a literal
   (`split_type*`, `split_lit`, `strip*_type`, `sub_byte_type`). A subscript of
   a literal is a view of a temporary `String` instead (`sub_byte_lit_type`).
   No method copies text.
10. **Subscripts.** `s[byte=...]`, `s[codepoint=...]` and `s[grapheme=...]`
    count bytes, codepoints and grapheme clusters
    ([characters](../characters/README.md), point 1).
    - An index `i` gives the view of the one character there. `byte=i` must
      be where a codepoint begins, and gives the whole codepoint, however many
      bytes it has (`sub_byte_mid`). An `Int`, a `UInt` or a `UInt8` is an
      index; a `Bool` or a text is `noMatchingMethod`, and a decimal literal
      `violatedConstraint` (`sub_byte_*_idx`).
    - A slice `a:b` gives the view of the text between two positions, for
      `byte` and `codepoint`; `grapheme=a:b` works on a view only, and is
      `noMatchingMethod` on a `String` (`gr2`, `gr3`). A bound is an `Int`,
      `None` or an `Optional[Int]`, whose empty value counts as omitted, so
      `s[byte=:s.find("=")]` works (`sp_slice_*`, `sp_find_slice_opt`). A step
      is `noMatchingMethod` (`sub_byte_stride`).
    - Bounds are checked when the subscript runs, and never adjusted. With
      `n` the length, the program fails unless `0 <= i < n`, or
      `0 <= a <= b <= n`, or if a byte position is inside a codepoint
      (`sub_byte_past*`, `sub_byte_mid_slice*`, `sub_cp_*`, `sub_gr_*`). It
      fails even if nothing uses the view (`or_13`, `or_14`, `or_15`).
    - A constant negative `byte=` index is `negativeIndex`, for a value folded
      to one too (`sub_byte_neg_lit`, `sp_neg_expr`). A negative bound of a
      slice, or a negative `codepoint=`, fails at run time (`sp_neg_const_cp`).
    - `s[1]` is `ambiguousStringIndex` and `s[1:2]` `ambiguousStringSlice` for
      a `String`; a view has no such message and gives `noMatchingMethod`
      (`sub_plain*`, `sub_span_plain`). Another keyword, or two, is
      `noMatchingMethod` (`sub_other_kw`, `sub_two_kw`).
    - A subscript is no place: assigning to it is `immutablePlace`
      (`sub_store`).
11. **Order.** The receiver, then the arguments in the order of the text; a
    keyword argument is evaluated where it is written (`or_1`, `or_2`). The
    text is read when the method runs, after its arguments, so an argument
    that changes it, as in `s.find("z", chg(s))`, is seen (`or_3`, `or_4`).
    A view taken by an earlier operand is not a late read: `print(s[byte=1:],
    chg(s))` is `invalidatedReference` (`or_5`).
12. **Which error.** An error inside an argument comes first, then the call
    as a whole: a wrong number of arguments, an unknown keyword or a wrong
    type is `noMatchingMethod` for a method with several forms (`split`,
    `strip`, `__getitem__`), and `arityMismatch` or `typeMismatch` for one with
    a single form (`find`, `splitlines`, `removeprefix`, `count`) (`er_*`,
    `find_*`, `split_int*`). An unknown method is reported before an error in
    its arguments (`er_6`).

## Status

Steps 1 to 3 of the loop are done: 812 probes in the four folders are recorded
at both of the suite's compiler settings. The model has most of the rule
and agrees on 733 of them. It has `chr`, `ord`, `ascii`, `atol`,
`atof` and `Float64(t)`, `find` and `rfind`, `count_graphemes()`,
`is_ascii_whitespace()`, `is_ascii_printable()`, the constants of `String`, the
views of a `String` (`strip`, `removeprefix`, subscripts with a unit,
`as_bytes()`, `StringSpan` and `StaticString`), `split` and `splitlines`, loops
over the characters, the codepoints and the bytes of a text, `Codepoint`, and
t-strings, written or held by a variable. The other 79 are in the folders'
`behind.json` under #1820. They wait for:

- t-strings that a list, a tuple or an Optional holds, and an import of
  `TString`;
- t-strings and views passed as a parameter `Some[Writable]` or `X: Writable`,
  and parameters with an origin parameter;
- what an iterator over a text does outside a loop, such as `len` of
  `s.codepoints()`, and `Codepoint.from_u32`;
- changes, copies and literals of a list of views;
- `join` of a slice or a view of a list (`join_slice`, `join_view`);
- a view as a value of a conditional expression, `s.append(c)`,
  `s.reserve_bytes(n)` and some keywords of `StringSpan`.

## Compiler bugs

These programs are left out of the probes.

- `s.split("", n)` ignores `n`. The library's documentation says that
  `StringSpan("123").split("", maxsplit=1)` is `['', '123']`. Modular has a
  report, `modular/modular#7971`.

## How it was checked

`text_*` are 400 calls on random texts, made of the characters that
the points above tell apart. A Python version of this rule predicted 1,440
further calls, all as the compiler gave them, and the recorded ones too.
