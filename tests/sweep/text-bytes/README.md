# Feature: texts made from bytes, and pointers to their bytes

Part of the feature "text methods, views of a String, t-strings and
characters" (#1820), whose first page is
[string-methods](../string-methods/README.md). `s.as_bytes()` is in
[characters](../characters/README.md), and views are in
[string-spans](../string-spans/README.md). This folder covers the way back,
from bytes to a text, and `unsafe_ptr()` of a view.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **A view of bytes.** `StringSpan(unsafe_from_utf8=b)` shows the bytes `b`
   as a text, without a copy and without a check. `StringSpan(from_utf8=b)`
   checks them first and raises `invalid UTF-8 at byte index 1`, with the
   position of the first byte that is wrong (`uf_*`, `m_22` to `m_25`,
   `ly_15`).
   - `b` is a `Span[UInt8]`, or what converts to one: a `List[UInt8]`, an
     `Array[UInt8, n]` or a list literal of numbers, which are bytes then, so
     300 counts as 44 (`uf_3`, `uf_11`, `uf_20`, `ly_9`).
   - Anything else is `noMatchingInit`: a `List[Int]`, a `String` or a
     literal, an empty `[]`, an argument without the keyword, one keyword more
     (`uf_10`, `uf_12`, `uf_30`, `uf_31`, `m_36`, `m_37`, `ly_10`).
2. **Its origin** is that of the bytes (`uf_13` to `uf_15`, `m_13`).
   - It keeps what owns them alive, a temporary list too (`uf_39`, `uf_40`).
   - A change of a list `l` as a whole makes the view invalid: `l.append(...)`,
     `l.reverse()`, a call that takes `l` as `mut`, whatever it does, and a
     `for ref` loop over `l` that assigns to its name (`uf_7`, `o_12`, `o_19`,
     `o_20`, `o_22`, `w_1`). A change of one element does not, and the text
     shows the new byte (`m_8` to `m_10`, `o_13`, `o_17`, `o_21`, `o_23`,
     `o_24`), nor does any change of an array (`m_12`, `o_25`).
     `swap(l[0], l[1])` is `argumentExclusivity` (`o_18`).
   - `s = String(StringSpan(unsafe_from_utf8=s.as_bytes()[1:3]))` is
     `argumentExclusivity`, by point 9 of `string-spans/` (`m_3`).
3. **As a result.** With a parameter `b: Span[UInt8, _]` the type
   `StringSpan[b.origin]` works (`m_2`, `uf_29`). A type that names the owner,
   `StringSpan[origin_of(self.b)]` or `StringSpan[origin_of(s)]`, is
   `unprovenConstraint`, as the view has the origin of what `b` holds, not of
   `b` (`uf_28`, `uf_41`, `uf_48`, `uf_49`, `o_1` to `o_6`, `o_8` to `o_10`).
   The origin of an element, `origin_of(self.b[0])`, works (`o_7`).
4. **`StaticString(unsafe_from_utf8=b)`** takes only bytes that never die,
   those of a literal (`uf_16`, `uf_17`), and so with `from_utf8=` (`m_29`,
   `ly_16`).
5. **`String`** has both forms, which copy, and
   `String(from_utf8_lossy=b)`, which cannot raise and puts U+FFFD for what is
   not UTF-8 (`uf_18`, `uf_19`, `uf_51`, `m_26`, `m_27`, `ly_*`). One stands
   for each longest run of bytes that could begin a codepoint, and for each
   byte that could not (`ly_1`). A `StringSpan` lacks the lossy form
   (`m_28`).
   - `String(b)` prints the list of numbers: `[97, 98, 99]` (`uf_32`).
   - A view does not become a `String` by itself: `typeMismatch` (`m_4`,
     `m_5`).
6. **`v.unsafe_ptr()`** of a view gives a pointer to the first byte that it
   shows, inside the memory of the text (`p_1`, `p_2`, `p_12` to `p_14`).
   - Its type is `Pointer[UInt8, origin_of(s)]` for a text `s`, and
     `Pointer[UInt8, ImmStaticOrigin]` for a `StaticString` (`p_15`, `p_16`).
     Either only reads: a write is `immutablePlace` (`p_8`, `p_9`).
   - `p[1]` and `p + 1` reach the bytes after it, and a zero byte follows the
     text of a literal (`p_5`, `p_18`, `p_19`, `p_24`, `p_25`). Two pointers
     into one text differ by the distance of their bytes (`p_3`, `p_30`).
   - It is valid as long as a view is: a change of the text ends it (`p_6`),
     and it keeps what owns the text alive (`p_7`, `p_31`).
   - A literal has no `unsafe_ptr`, nor has an iterator (`unknownAttribute`,
     `p_10`, `p_11`, `p_17`, `p_32`, `p_34`), and the pointer has no `load`
     (`p_23`).
   - There is no way back with `ptr=`: `noMatchingInit` (`p_35` to `p_37`).

## How it was checked

The probes came in four rounds, and the rule was read from them. The runs of
point 5 are the "maximal subparts" of the Unicode standard, chapter 3: Python's
`bytes.decode("utf-8", "replace")`, which follows it, gives the same text for
the 21 lists of bytes of `ly_1`.
