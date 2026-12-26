# Feature: what an implicit conversion costs an overload

Part of the choice between overloads
([variadic-overloads](../variadic-overloads/README.md), #1917), found while
looking at which one takes a `String`, a `StringSpan` or a `StaticString`
([string-methods](../string-methods/README.md), #1820). That page compares
first "the number of implicit conversions". This folder says how they count.

## Rule

This rule explains the recorded result of every probe in this folder.

1. **A literal counts once, any other value twice.** The conversion of the
   literal of a number, a text or a list counts 1, also of `-1` and
   `2 * 3 - 1` (`nli_*`, `nl2_*`). The conversion of a variable, a call, an element or a
   constant such as `True` or `UInt8(3)` counts 2 (`p_*`, `opt_*`, `w_*`,
   `u8_v_*`, `true_opt_*`). So with `f(a: Optional[Int], b: Int)` and
   `f(a: Int, b: Float64)`, the call `f(i, 1)` takes the second one, although
   each needs one conversion (`oe_*`).
2. **Which conversions there are:**

   | From | To | Counts |
   | --- | --- | --- |
   | a literal of a text | `String` | 0 |
   | a literal of a text | `StaticString`, `StringSpan`, `Optional[String]` | 1 |
   | `StaticString` | `StringSpan` | 0 |
   | `StaticString` | `String` | 2 |
   | `String` | `StringSpan` | 2 |
   | a literal of a number | another number, `Optional[Int]`, a vector, a struct with an `@implicit` initializer | 1 |
   | a value | an `Optional` of it, a vector, a struct with an `@implicit` initializer | 2 |
   | `None` | any `Optional` | 0 |
   | a list literal | `List`, `Array` | 1 |
   | a list literal | `Span` | 2 |
   | `List`, `Array` | `Span` | 2 |
   | `Bool` | `Scalar[DType.bool]` | 2 |
   | a pointer that may change its target | one that may not | 2 |
   | a function that cannot raise | the type of one that can | 1 |

   A `StringSpan` becomes no other text, a literal of a text no
   `Optional[StaticString]` (`fs_*`), one of an integer no
   `Optional[Float64]` (`ofl_*`), and a list literal no `Optional[List[Int]]`,
   although it is counted as if it did: where that overload wins, the call is
   `noMatchingInit` (`ll_*`, `spa_*`). A pointer to a variable does not become one of
   `ImmutAnyOrigin` (`pm_*`).
3. **What a conversion makes is a temporary**, and its mismatch with the
   convention of the parameter, which decides next, is:
   - none for one kept in memory, such as a `String` or an
     `Optional[String]`, for a read and a `var` parameter alike. The two are
     then ambiguous (`ae_*`);
   - one for an `Optional` that holds a value passed by register, such as an
     `Optional[Int]`, again for both (`opt_i*`, `os_*`);
   - that of a constant for anything passed by register itself, such as a
     `StringSpan` or a `Float64`: none for a read parameter and one for a
     `var` one (`p_val_*`, `rv_*`).
4. A `StringSpan` or a `Span` parameter binds an origin, so it counts as a
   `ref` one does among the parameters in brackets, which decide last
   (`spv_*`, `p_place_*`).
5. The result of a function that gives a view, such as `s.strip()`, is an
   owned value and no place, although it has an origin (`ob_13`, `oc_1d`,
   `oc_3b`).

6. **A list literal** never converts to an `Optional[List[Int]]`, but the overload is a candidate
   with one conversion. Where it wins, or is alone, the call is `noMatchingInit`, and so for a variable of
   that type (`lir_a` to `lir_n`, `lir_u`). A `Span` parameter takes one in the same way. An empty
   literal fits neither: `noMatchingInit` when nothing else fits (`lir_s`, `lir_t`).
   A literal of a dictionary or a set makes no `@implicit` conversion and fits a parameter only when its elements do,
   with no count for how they convert (`lit_*`). `{}` is a dictionary before it is anything else (`liu_*`).

The compiler's message shows the count: "each candidate requires 2 implicit
conversions" for one converted variable.

## How it was tested

One kind of conversion at a time was weighed against literals: the call
`f(x, 1, ..., 1)` chooses between `f(a: To, b: Int, ...)`, which converts
only `x`, and `f(a: From, b: Float64, ...)`, which converts the `k` ones.
The number `k` at which the answer changes gives what the first conversion
counts, and a tie there compares the mismatches. This was done for 72 kinds;
the last part of a probe's name is `k`, and only the programs beside a change
are recorded, or the first three where the answer never changes. The rule was read from the first 20 kinds and explained the
others, and the 130 programs with hand-written pairs of overloads
(`ov_*`, `oa_*` to `oe_*`) that no plain count had explained.

## Status

The model follows the rule.
