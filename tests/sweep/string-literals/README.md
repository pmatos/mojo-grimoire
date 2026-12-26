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
   (`concat_receiver`), and it can be written no more than the result of a call:
   a member that its type lacks is `unknownAttribute`, and any other write
   into it is `immutablePlace`. A `List` operator takes its left operand by
   value, so the `implicitCopy` of a list there comes first (`write_*`,
   `binop_field_store`, `binop_index_store`).
5. **A literal is not a place.** Passing it to a `mut` parameter gives
   `immutablePlace` (`arg_to_mut_string`).
6. **Escapes.** The escapes `\t`, `\n`, `\"`, `\\` and `\xHH` give their
   character. An unknown escape is rejected with a diagnostic that has
   no class yet (`escape_unknown`).
7. **Joining.** A literal's `join` is a String's: it takes one list or
   array of `Writable & Copyable` elements (`join_single`, `join_more`,
   `join_array_var`, `join_bools`, `join_nested_var`), and gives a String
   (`join_type`). An empty, mixed or nested list literal, a list literal
   of `None` or of a struct that cannot be written, and an `Int` give
   `typeMismatch` (`join_empty_lit`, `join_mixed_lit`, `join_nested`,
   `join_none_elems`, `join_struct_list`, `join_int_arg`); no argument or
   two give `arityMismatch` (`join_none`, `join_two`). The receiver is
   evaluated first (`join_order`).
8. **Formatting.** A literal's `format` does not raise: its template is
   checked when its function is instantiated, against the number of
   arguments, so an error there is `violatedConstraint`
   (`format_missing`, `format_oob`, `format_mixed`, `format_named`,
   `format_spec`, `format_stray`, `format_unclosed`, `format_conv_a`),
   also for a copy or a sum of literals (`format_copy_lit`,
   `format_concat_lit`), and a function that is never called is not
   checked (`format_uncalled`). `{!r}` writes a representation:
   text in single quotes with `\'`, `\\`, `\n`, `\t`, `\r` and
   `\xHH` for the other ASCII control characters, `Int(n)`, `True`, and
   a list or an array with its type, an `Int` element being
   `SIMD[DType.int, 1]` (`repr_str`, `repr_list`, `repr_mixed`,
   `format_conv_r`). An argument that cannot be written is
   `notPrintable` (`format_none_arg`, `format_struct`). A `StaticString` is written as a text
   (`sf_*`, in `format_static.cases.json`).

9. **Members that are values.** The programs are in `constants.cases.json`.
   `"ab".value` has a type of its own, which only the compiler can
   name. A variable may hold it, a copy or a transfer leaves it in place, and it
   may be assigned again, with the value of another text too (`value_reassign`). It has no
   attributes, not even `copy`, no operators and no conversions
   (`value_attribute`, `value_equal`, `value_other_type`), and cannot be printed.
   A variable that holds a text is a `String`, which has no `value`
   (`value_variable`). `_From` and `ConversionToPythonErrorType` name types: they
   may be discarded, and a call `"ab"._From()` fits no initializer (`from_call`). The three flags
   such as `__unsafe_is_trivially_copyable` are `True` for a literal, a
   `StaticString` and a view (`trivial_flags`, `trivial_flags_static`).
10. **Parameters of the type `StringLiteral`.** The programs are in `parameters.cases.json`.
   `def f(name: StringLiteral)` takes only a literal: one that the call writes, a sum of literals, a constant whose
   type is that of a literal, or another such parameter (`sl_print`, `sl_joined`, `sl_comptime`, `sl_pass_on`).
   A `String`, a `StaticString`, a constant of the type `String`, a conditional of two literals and a number are
   `typeMismatch` (`sl_string`, `sl_static`, `sl_comptime_string`, `sl_conditional`, `sl_int`). The text is a
   parameter that the argument gives, as the length of `v: SIMD` is, so each literal has a copy of the function of its
   own, and the function is no value that a variable holds (`sl_function_value`, `arityMismatch`). In the function
   the name has the members of a literal, and converts to a `String`, a `StaticString` and a view as one does
   (`sl_to_string`, `sl_to_static`, `sl_length`, `sl_plus`, `sl_local`). Among overloads that need as many conversions it is the best fit
   for a literal, whatever the conventions are (`sl_overload_*`, `ol_owned`, `ol_both_owned`; the programs `ol_*` are in
   `literal_overloads.cases.json`). A `String` takes a literal with no conversion, so `g("a", 1)` runs
   `(String, Int)` and not `(StringLiteral, Float64)` (`ol_crossed_number`), and `(String, StringLiteral)` beside
   `(StringLiteral, String)` is `ambiguousCall` (`ol_crossed`). `__getattr__(self, name: StringLiteral)` gets the name of the attribute
   (`sl_getattr_*`, `sl_equal_chain`). A result or a field cannot leave the text open, `invalidType`
   (`sl_return`, `sl_field`), and `var x: StringLiteral = "ab"` is `typeMismatch` (`sl_var_annotation`,
   `sl_list`).

The members that the model lacks for both types, such as `find` and
`split`, are outside the subset by the ruling of 2026-12-17 on #243;
`count`, the case and digit tests, repetition, padding and `format`'s
template are probed in `../string-members/`.

## Probes

Every `.mojo` here is recorded on the pin. The three programs that left
the suite for #180, `range_lit`, `list_index_lit` and `list_pop_lit`,
return to `tests/conformance/rejected/` when the model agrees with them.
