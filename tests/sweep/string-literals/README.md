# Feature: quoted literals in expressions

A feature of the rule loop, part 2 of #238
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the members of a literal and of a
String are modelled in #238. How far the members whose types the model
lacks go is an open question on #238.

## Rule

The rule that explains every recorded probe:

1. **The type of a literal holds its text.** A quoted literal, or several
   adjacent ones, is a value of type `StringLiteral["text"]`. `+` of two
   literal values gives the literal of the joined text
   (`copy_assign_concat`). Two literal types with different text are
   different types (`copy_assign_other`).
2. **A stored literal becomes a `String`.** A literal value that
   initializes a `var` without an annotation, an element of a list or
   array literal, or a `ref` gives a `String` with the same text
   (`stored_var_is_string`, `copy_in_array`, `ref_assign_other`). So does
   passing it where a `String` is expected: a parameter, a field, a
   return value, an annotated `var` or an assignment. The one exception
   is an explicit `copy()` of a literal value: a `var` or a `ref` that it
   initializes keeps the literal type (`copy_assign_string`,
   `copy_twice`, `ref_copy_assign`), however copies and sums nest
   (`copy_copy_print`, `copy_chain_assign`, `copy_sum_copy`). A literal
   converts to a `String` parameter of an overload, of a method and of
   a struct's operator (`overload_fn`, `overload_method`,
   `struct_radd_lit`), where the parameter's convention breaks no tie
   (`overload_read_var`, `overload_read_mut`), and literal elements are `String` elements for
   `len`, `List[String](…)` and a comparison with a `List[String]`
   (`len_literals`, `list_init_literals`, `list_string_eq_literals`). Such a variable cannot be passed to a `mut String`
   parameter or used with `+=`, which give `typeMismatch`
   (`copy_to_mut_param`, `copy_iadd`).
3. **Operators on a literal.** With a literal value on its left, `+`
   joins another literal or a `String`, and the comparisons compare the
   text with a literal or a `String`. Any other right operand gives
   `noMatchingMethod` (`lit_concat_int`, `lit_order_int`,
   `lit_eq_bool`), as does an `Int` on the left with a String or a
   literal on the right (`int_concat_lit`, `int_add_string`).
   `"ab" * n` repeats by an `Int`, and a count of zero or less gives
   empty text; `n * "ab"` and `"ab" * True` give `noMatchingMethod`. An
   open list literal on the right of `*` is an `Int`
   (`repeat_list_operand`). Only the operator is overloaded: a named
   call such as `"ab".__add__(1)`, `"ab".__lt__(1)` or
   `"ab".__mul__(True)` has a single candidate, so a misfit gives
   `typeMismatch` and a wrong number of arguments `arityMismatch`
   (`named_add_int`, `named_lt_int`, `named_mul_bool`, `named_mul_arity`,
   `named_mul_extra`, `named_eq_arity`). That candidate of `__add__`
   adds only a literal, so a `String` argument gives `typeMismatch`,
   though the operator `+` takes one (`named_add_string`). A literal has
   no `__imul__` (`named_imul`).
   Negation and subtraction give `missingMethod`. `not`, `and`, `or`,
   `if` and `while` use the truth of the text, as for a `String`, and
   `and` or `or` on two text values gives a `String` (`and_type`,
   `and_string_type`).
4. **Methods of a literal.** A method that a literal shares with a
   `String` gives the same result, except that `copy()` gives the literal
   type: `upper`, `lower`, `byte_length`, `startswith`, `endswith`,
   `__bool__`, the raising `__int__`, and the comparison and `__add__`
   methods. A name that the literal type lacks gives `unknownAttribute`,
   even when `String` has it, such as `replace` or `__iadd__`
   (`concat_replace`). A method named without a call gives
   `unsupportedBoundMethod`, modelled or not, or `ambiguousCall` when
   the literal overloads it, as it does `split` and `__init__`
   (`bound.cases.json`); a literal declares `strip` and `__eq__` once.
   `"ab".copy().replace(…)` lacks the attribute too (`replace_lit_var`). A subscript, a slice or `len` gives the
   `String` diagnostic, also on a variable of a literal type
   (`copy_index_store`, `print_bound_copy`); `print` of a method named
   without a call is a `typeMismatch` (`print_bound_lit`). A
   parenthesized operator expression may be the receiver of a member
   (`concat_receiver`). A write into it, a subscript of it and its
   transfer are outside the subset (`binop_field_store`,
   `binop_var_index`, `binop_transfer`).
5. **A literal is not a place.** Passing it to a `mut` parameter gives
   `immutablePlace` (`arg_to_mut_string`).
6. **Escapes.** The escapes `\t`, `\n`, `\"`, `\\` and `\xHH` give their
   character. An unknown escape is rejected with a diagnostic that has
   no class yet (`escape_unknown`).

The members that the model lacks for both types, such as `find`,
`join` and `format`, are part 2b of #238 or wait on the open question
there; `count`, the case and digit tests, repetition and padding are
probed in `../string-members/`. `format` with a literal format string is checked when
the program is compiled: `"{} {}".format(1)` fails, with a diagnostic
that has no class yet.

## Probes

Every `.mojo` here is recorded on the pin. The three programs that left
the suite for #180, `range_lit`, `list_index_lit` and `list_pop_lit`,
return to `tests/conformance/rejected/` when the model agrees with them.
