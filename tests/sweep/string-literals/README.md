# Feature: quoted literals in expressions

A feature of the rule loop, part 2 of #238
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the members of a literal and of a
String are modelled in #238. How far the members whose types the model
lacks go is an open question on #238.

## Hypothesis

A first statement of the rule, fitted to the probes recorded so far:

1. A quoted literal is a value of type `StringLiteral`. Stored in a
   variable without an annotation, as an element of a list or array
   literal, or passed where a `String` is expected, it gives a `String`
   with the same text (`var_infer`, `list_literals`, `arg_to_string_param`).
   The result of `.copy()` on a literal is still a `StringLiteral`, even
   once stored (`lit_copy_type`).
2. An operator with a literal on its left uses the literal's overloaded
   methods. `+` joins a literal or a `String`, `*` repeats by an `Int`
   (a count of zero or less gives empty text), and the comparisons
   compare the text with a literal or a `String`. Any other operand gives
   `noMatchingMethod` (`lit_concat_int`, `lit_order_int`, `repeat_bool`).
   So does `Int * literal`. Negation and subtraction give
   `missingMethod`.
3. A method of a literal acts as the `String` method of the same name,
   with the same result: `upper`, `lower`, `byte_length`, `startswith`,
   `endswith`, `count`, `count_codepoints`, `join`, `format`, the
   `ascii_` padding methods, `isupper`, `islower`, `is_ascii_digit`,
   `__bool__`, and the raising `__int__`. A name that `StringLiteral`
   lacks gives `unknownAttribute`, such as `replace` or `__iadd__`.
   A subscript, a slice or `len` gives the `String` diagnostic.
4. A literal is not a place: passing it to a `mut` parameter gives
   `immutablePlace`.

`format` with a literal format string is checked when it is compiled:
`"{} {}".format(1)` fails, with a diagnostic that has no class yet.

## Probes

Every `.mojo` here is recorded on the pin. The three programs that left
the suite for #180, `range_lit`, `list_index_lit` and `list_pop_lit`,
return to `tests/conformance/rejected/` when the model agrees with them.
