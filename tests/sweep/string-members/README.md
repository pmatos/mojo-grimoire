# Feature: the members of a stored String

A feature of the rule loop, opened by the review of the storage part of
#238 ([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The members of a quoted literal are probed in `../string-literals/`.

## Rule

The rule that explains every recorded probe:

1. **A String has the members that the pin's standard library
   declares.** A call of one runs it. A method named without a call is a
   closure, which gives `unsupportedBoundMethod` (`find_bound`), except
   an overloaded one, which is `ambiguousCall` by the rule of
   [error-classes](../error-classes/README.md#the-rule) (`eq_bound`):
   the `bound*.cases.json` files name each member, and find nine overloaded
   (`strip`, `lstrip`, `rstrip`, `split`, `resize`, `write`, `__init__`,
   `__eq__`, `__ne__`). Either leaves the argument pack of `print`
   unresolved (`print_bound_strip`, `typeMismatch`) and fits no
   initializer of `String` (`string_bound_join`). A member that is not a
   method, a constant such as `ASCII_LETTERS` or a private field, gives
   a value (rule 10). Only a name that String lacks gives `unknownAttribute`
   (`lacked_member`). A call of a member whose types the model does not
   have yet is outside the subset (exit 3), by the human's ruling of
   2026-12-17 on #243: `find_call` and `strip_call`.
2. **Counts.** `count(substr)` counts the non-overlapping occurrences
   from the left, and the empty text occurs once more than the receiver
   has bytes (`count_empty_utf8`, `count_call`). Its parameter takes a
   String or a literal, and a `Bool` or an `Int` gives `typeMismatch`
   (`count_bool`, `count_list`, `count_place_string_mut`).
   `count_codepoints()` counts scalar values (`codepoints_more`).
3. **Case and digit tests.** `isupper()` holds when no character
   changes on uppercasing and at least one changes on lowercasing, and
   `islower()` swaps the two (`case_unicode`, `case_mixed`). A program
   that compared the rule with both methods for every scalar value,
   alone and after `A` or `a`, found no difference on the pin.
   `is_ascii_digit()` holds for nonempty text of ASCII digits
   (`digit_more`).
4. **Repetition.** `s * n` and `s.__mul__(n)` repeat the text, and a
   count below one gives empty text (`repeat`, `repeat_method`,
   `repeat_neg_string`), as does empty text, however large the count
   (`repeat_empty_large`). An open list literal on the right is an `Int`
   (`repeat_list_operand`). The result is a `String` (`repeat_type`). A
   String's `__mul__` has one candidate, so a `Bool` gives `typeMismatch`
   (`repeat_string_var_bool`); a literal's is overloaded
   (`../string-literals/repeat_bool`). `2 * s`, `"ab" * "c"` and `s *= 2`
   give `noMatchingMethod`, `noMatchingMethod` and `missingMethod`
   (`repeat_rmul`, `repeat_string_str`, `repeat_imul`): `p *= e` calls
   `__imul__`, which neither a String nor a literal declares
   (`imul_literal_var`), after it requires a destination that may change
   (`imul_immutable`); a named call of `__imul__` lacks the attribute
   (`imul_named`). The same holds for `-=` (`isub_literal_var`),
   and `+=` on a variable of a literal type is `typeMismatch`
   (`iadd_literal_var`).
5. **Padding.** `ascii_rjust`, `ascii_ljust` and `ascii_center` pad to a
   width in bytes with the first byte of a fill, a space by default;
   text at least as wide is returned as it is, and `ascii_center` puts
   the smaller half on the left (`just_center`). The fill is a
   `StaticString`, which a value of a literal type converts to and a
   `String` or an `Int` does not (`just_lit_type_fill`, `just_sum_fill`,
   `just_var_fill`, `just_string_fill`, `just_int_fill`). An empty fill
   fails when padding is needed (`just_empty_fill`, `just_fill_after`),
   and so does a fill past ASCII only then (`just_fill_unused`). A fill of
   two bytes pads with the first (`just_multibyte_fill`), though the
   library documents a single byte.
6. **Replacement.** `replace(old, new)` replaces each non-overlapping
   occurrence of `old` from the left (`replace_call`, `replace_overlap`,
   `replace_unicode`). The empty text occurs before each character and
   not after the last, and empty text stays empty (`replace_empty_old`,
   `replace_empty_cases`). Both parameters are `StringSpan`s, which a
   String or a literal converts to, and `replace` has one candidate, so
   an `Int` or a `Bool` gives `typeMismatch` (`replace_int`,
   `replace_bool`) and a third argument `arityMismatch` (`replace_three`,
   `replace_arity`). The result is a `String` (`replace_type`), and its
   arguments may be places, the receiver included (`replace_place_args`).
7. **Arity.** A missing or extra argument gives `arityMismatch`
   (`count_none`, `count_two`, `pred_arg`).
8. **Joining.** `sep.join(xs)` writes the elements of one list or array
   as `print` writes them, with `sep` between them (`join_call`,
   `join_int_list_var`, `join_mut_list`); its parameter is a `Span` of
   `Writable & Copyable` elements, so a String gives `typeMismatch`
   (`join_string_arg_var`). It borrows the list mutably when the list may
   change, so `xs[0].join(xs)` gives `argumentExclusivity` for a variable
   `xs`, and so do a part of `xs` as the argument and a view of `xs[0]` as the
   receiver (`join_own_element`, `join_own_first`, `join_part`, `join_strip`).
   In a function that only reads `xs` the call is valid (`join_fixed`), and so
   it is for two fields of one value (`join_field`). The literal receivers are in
   `../string-literals/join_*`.
9. **Formatting.** `t.format(…)` writes its arguments into the template
   `t`, and raises the template's first error from the left: a caller
   that does not raise gives `raisingCall` (`format_string_nonraising`),
   and a raising one catches it (`format_string_raises`,
   `format_string_errors`, `format_raise_in_call`). The 99 templates of
   `format_template.cases.json` fix the rule: `{}` takes the next
   argument, `{n}` the argument at the position that `Int(n)` reads,
   spaces and underscores included (`{ 1 }`, `{1_0}`), `!r` the
   representation and `!s` the text; `{{` and `}}` are braces. The
   errors are an unclosed or stray brace, `Automatic indexing require
   more args in *args`, `Index n not in *args`, `Index name not in
   kwargs` (a field that is not a number, such as `{x}` or `{:5}`),
   `Cannot both use manual and automatic indexing`, `Empty conversion
   flag.` and `Conversion flag "q" not recognized.`, the conversion
   checked before the name. A struct that cannot be written is
   `notPrintable` (`format_string_struct`).
10. **Constants.** The programs are in `constants.cases.json`. Eight
   numbers of the type `Int` say how a String keeps its text. Seven have two
   names, such as `INLINE_CAPACITY` and `_inline_capacity`, and
   `_niche_flags` has one (`const_type_upper`, `const_type_lower`,
   `const_niche_upper`). The type gives them, and so does any value of the type,
   which is not read: a variable, also after it was moved out
   (`const_moved`), a field and an element. The call in `make().INLINE_CAPACITY`
   runs all the same (`const_call`). A field that was moved out is still
   `partiallyDestroyed` (`const_field_moved`). A constant is known at compile time
   (`const_comptime`, `const_array_size`) and is no place: an assignment, `+=` and a
   `mut` argument give `immutablePlace`, a `ref` gives `escapingReference`
   and a transfer `transferFromConstant`. A call of it is a call of an `Int`,
   `missingMethod` (`const_call_member`). A view and a literal have none of them
   (`const_view`, `const_literal`). `ConversionToPythonErrorType` is
   the name of the type `Error`, so a variable cannot hold it, and `_InteriorOrigin` is an origin that
   takes parameters, `notMaterializable` in a variable. Both may
   be discarded, and `print` of them is `notPrintable`.

11. **`__len__`.** The programs are in `length_method.cases.json`. A String and a view declare `__len__` only to
   say that a text has several lengths: naming the method or calling it without an argument is
   `ambiguousStringLength`, with an argument `arityMismatch`. A literal has no such method (`unknownAttribute`).
   In `String.__len__(x)` a literal becomes a String, as for each method that a literal lacks
   (`length_type_literal_lacks`), and anything else that is no String is `typeMismatch`, a view too.

## Gaps

- A fill whose first byte is not ASCII pads with that byte alone,
  giving output that is not UTF-8, as `"ab".ascii_rjust(5, "é")` does on
  the pin. The recorder cannot store such output, so that probe is not
  kept. Padding with such a fill, however it is written, stops the
  model's run as outside the subset (`just_copy_fill`).
- The private fields `_ptr_or_data`, `_len_or_data` and `_capacity_or_data`
  depend on where the bytes of a text lie, which the model does not say (#1903).
- A repetition or padding of more bytes than the run's fuel left stops
  it with `outOfFuel`, as a list's `resize` does.
- A struct that `join` or `format` writes, by its writer or as its
  representation, stops the model's run as outside the subset until the
  interpreter runs a struct's writer for them
  (`../string-literals/join_writable_struct`, `format_writable_struct`).
