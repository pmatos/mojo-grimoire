# Feature: overloads that take texts

A part of the feature of text (#1820)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). A text
is a `String`, a `StaticString`, a `StringSpan` or a literal, and a function of
the library often has one declaration for each. This folder finds what the
first step of the general rule
([variadic-overloads](../variadic-overloads/README.md)), the number of implicit
conversions, counts for them. The missing names of the library (#2079) need it,
since `SourceLocation` takes a `StaticString`.

## Rule

This rule explains the recorded result of every probe in this folder. The names
of the probes leave out `to_`.

1. **What converts.** A literal becomes any of the three types. A `String`
   becomes a `StringSpan`, and no `StaticString` (`static_int_sv`). A
   `StaticString` becomes a `String` or a `StringSpan`. A slice of a `String`,
   which is a `StringSpan`, becomes neither of the others.
2. **What it costs.** In halves of a conversion:

   | Argument | `String` | `StaticString` | `StringSpan` |
   | --- | --- | --- | --- |
   | a literal | 1 | 2 | 2 |
   | a `String` | 0 | no | 2 |
   | a `StaticString` | 2 | 0 | 0 |

   A literal of a number costs 1 for its own type, `Int` or `Float64`, too, and
   2 for any other type of numbers. So `f("a", 1)` is ambiguous between
   `(StaticString, Int)` and `(String, Float64)`: 2 + 1 and 1 + 2 (`q25`, `s1`,
   `s8`). The whole numbers in the text of that error are these sums, halved and
   rounded down. Constants such as `1 + 2` and `"a" + "b"` are literals
   (`s8`, `s11`).
3. **The later steps** are those of the general rule. A text that becomes a
   `String` is a temporary, and costs nothing for `var` or for a read
   parameter (`q7`, `q8`). One that becomes a `StaticString` or a `StringSpan`
   is passed as a constant that fits in registers: 0 for a read parameter, 1
   for `var`, 2 for `ref` (`q12` to `q18`). A `StringSpan` written with no
   origin leaves two parameters open, the origin and whether the text may
   change, so between equals `StaticString` wins over it (`static_span_lit`),
   and `String` too. The two count as much as two parameters in brackets
   (`open_text_*`) or as a `ref` parameter (`q23`, `open_ref_*`). So it is for
   `Span[T, _]`, while `ImmSpan[T, _]` and `MutSpan[T, _]` leave only the origin
   open (`open_read_*`, `open_change_*`).

A conversion never fits a `mut` parameter (`conv_mut_*`).
