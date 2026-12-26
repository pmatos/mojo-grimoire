# Feature: characters, and numbers read from text

Part of the feature "text methods, views of a String, t-strings and
characters" (#1820), whose first page is
[string-methods](../string-methods/README.md). This folder covers loops over
a text, `Codepoint`, `ord`, `chr`, `ascii`, the constants of `String`, and
`Int`, `atol`, `Float64` and `atof` of a text.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **Three units.** A text is a sequence of bytes in UTF-8, of codepoints, and
   of *grapheme clusters*, what a reader calls a character. The clusters are
   the extended ones of Unicode's UAX #29, among them `\r\n`, a letter with
   its accents, a flag and a joined emoji (`iter_graphemes`,
   `clusters_*`).
2. **Loops.**
   - `for c in s` runs over the clusters, for a `String`, a view and a literal
     (`iter_string`, `iter_type`, `iter_lit`). Each `c` is a view of `s`.
   - `s.codepoint_slices()` gives a view for each codepoint,
     `s.codepoints()` a `Codepoint`, `s.bytes()` a `UInt8` for each byte, and
     `s.graphemes()` the clusters again; `s.grapheme_indices()` gives pairs
     of a byte position and a cluster. `codepoint_slices_reversed()` goes
     backwards (`iter_*`, `it_*`).
   - These work in `enumerate`, `List(...)` and comprehensions. The text
     itself does not: `reversed(s)`, `enumerate(s)` and `List(s)` are
     `noMatchingInit` (`iter_rev`, `iter_enum`, `list_of_string`).
   - `s.as_bytes()` is a `Span[UInt8]`, a view of the content (`it_13`,
     `it_17`). See "Compiler bugs" for a store into it. A byte
     does not compare with an `Int`: `s.as_bytes()[0] == ord("a")` is
     `typeMismatch` (`it_18`, `it_20`).
   - `s.byte_length()`, `s.count_codepoints()` and `s.count_graphemes()` count
     them.
   - All of these are views of `s` for the rule of invalidation
     ([string-spans](../string-spans/README.md), point 7), even the ones that
     give numbers, as the loop reads `s` each round (`it_3`).
3. **`Codepoint`** is a small value that copies implicitly.
   - `Codepoint("a")` of a literal, or of a `UInt8`, cannot raise. An integer
     literal becomes a `UInt8`, so `Codepoint(300)` is `,`, number 44
     (`sc_cp_big_literal`). Of any other text it raises unless the text is one
     codepoint (`cp_ctor*`, `sc_cp_ctor*`, `nm_ord_codepoint`). An `Int` is
     `noMatchingInit`.
     `Codepoint.from_u32(n)` gives an `Optional`, empty for a surrogate and
     past U+10FFFF (`it_40`).
   - It has the comparisons, with another `Codepoint` only (`typeMismatch`),
     and no arithmetic: `missingMethod` (`sc_cp_*`, `it_6`, `it_44`).
     `Int(c)` and `c.to_u32()` give its number, `String(c)` its text, and
     `repr(c)` is `Codepoint(97)`.
   - A method as a value is `unsupportedBoundMethod`, `ambiguousCall` for one
     with several forms (`bc_*`).
   - It isn't a text: `ord(c)` and `c in "abc"` are rejected (`it_42`,
     `it_46`).
4. **`ord(t)`** gives the number of the one codepoint of `t`. On a literal it
   cannot raise. On any other text it can, so it needs a function that may:
   `raisingCall` otherwise (`ord1` to `ord3`). The messages are
   `ord() expected a single codepoint, but got a string of 3 codepoints: 'abc'`
   and `... but got an empty string` (`nm_err_type_ord`).
5. **`chr(n)`** gives a `String` of one codepoint. A surrogate, or a number
   past 0x10FFFF, fails at run time (`chr*`, `nm_chr_many`). See "Compiler
   bugs" for a negative number.
6. **`ascii(t)`** gives the text in quotes, with `\\`, `\n`, `\t`, `\r`, and
   every other byte that isn't printable ASCII as `\xNN`, one for each byte of
   a longer codepoint. The quotes are `'`, or `"` when the text has a `'`; a
   `"` inside is not escaped even then (`ascii1`, `sc_ascii_quote`). `repr`
   keeps the codepoints that ASCII lacks, and always has `'`, escaped inside
   (`repr_str`).
7. **Constants.** `String.digits`, `ascii_lowercase`, `ascii_uppercase`,
   `ascii_letters`, `hex_digits`, `oct_digits`, `punctuation` and `printable`
   are literals, read from the type or from a value (`it_35` to `it_39`).
8. **`Int(t)`**, the same as `atol(t, 10)`, can raise.
   - It skips whitespace at both ends: the ASCII part of the list of
     [string-methods](../string-methods/README.md), point 4. Then it takes one
     optional sign, and digits with single `_` between them (`nm_int`).
   - `atol(t, base)` takes a base from 2 to 36, or 0, with the letters in
     either case. `0x`, `0o` and `0b` are allowed when they fit the base, and
     choose it for base 0, where a plain number is decimal. One that begins
     with 0 may hold only `0` and `_` up to the end of the text (`nm_atol`,
     `nm_atol_base`). So base 0 rejects a zero with whitespace after it,
     `atol("0 ", 0)`: a likely bug,
     [issue-1820-atol-zero.json](../../../docs/conformance/compiler-bugs/issue-1820-atol-zero.json),
     so no probe holds it.
   - The messages are `String is not convertible to integer with base 10:
     '12a'`, with the text as it is between the quotes, and one of its own for
     a number that doesn't fit an `Int`. That one comes as soon as the
     magnitude exceeds the limit divided by the base and a character that is
     no whitespace follows, whatever it is (`int_*`, `nm_int_noraise`).
   - `UInt(t)`, `UInt8(t)`, `Float32(t)` and `Int(t, 16)` are
     `noMatchingInit` (`nm_uint*`, `nm_f32`, `nm_int_base`). `Bool(t)` tests
     that `t` isn't empty (`nm_bool`).
9. **`Float64(t)`**, the same as `atof(t)`, can raise. After the same
   whitespace and one sign come digits with at most one `.`, at least one
   digit, then an optional `e` or `E` with a sign and digits. `f`, `F` or `Ff`
   may end it. `nan`, `inf` and `infinity` are taken in any case.
   - The result is the closest `Float64`, ties to even, for any number of
     digits, `inf` when too large and 0 when too small (`nm_float`,
     `float_*`).
   - The messages name what is wrong: the first character, the last one, or
     anything between (`nm_float`, `fl_suffix`).

10. **Number types with too many arguments.** `Int("ff", 16)`, `Bool(1, 2)`, `Int8(1, "a")` and
    `Int("12", base=16)` are `noMatchingInit`, once the names in the arguments are known
    (`num_*`). `Int()` is 0 (`num_none`).
11. **`ord` and `from_u32` named on a value**, `c.ord("b")`, do what they do on the type,
    without the value (`value_*`). `c.ord()` is `noMatchingMethod`, `Codepoint.ord()`
    `noMatchingInit`.
12. **A function as an argument of a text's method.** The name of an overloaded function
    is `ambiguousCall`, wherever a text could stand: `s.find(ko)`, `s + ko`, `ko in s`,
    `String(ko)`. Where a number is expected, or for a function with one declaration, it is
    `typeMismatch` (`fn_*`).

## Rejections with no class

These programs are left out of the probes, as their diagnostic has no class:
`ord` and `Codepoint` of a literal that isn't one codepoint, such as
`ord("abc")`, fail when the function is instantiated ("constraint failed").

## Compiler bugs

These programs are left out of the probes.

- `chr(n)` for a negative `n` gives a text with the byte `n % 256`, mostly no
  valid UTF-8, where other wrong numbers fail. Modular has a report,
  `modular/modular#7860`.
- `s.as_bytes()[0] = 88` stores into the bytes that `s` shares. It changes
  every copy of a long text, and when `s` still holds a literal it does
  nothing at -O3 and crashes at -O0. The draft of a report is in
  [issue-1820-as-bytes-store.json](../../../docs/conformance/compiler-bugs/issue-1820-as-bytes-store.json).
- `Float64("+-1")` is -1. Modular fixed it after the reference version.

## How it was checked

`float_*`, `int_*` and `clusters_*` are random texts for `Float64`, `atol` and
the clusters. A Python version of this rule predicted 600 further cases of
`atol` and 480 of clusters, all right, and all but one of 480 of `Float64`,
which was a bug of the Python version since corrected.
