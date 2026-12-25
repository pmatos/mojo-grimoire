# Feature: the type of a literal

A feature of the rule loop (#1598)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)).
The human ruled on 2026-12-17 that the issues below, each one program on
which the model and the compiler disagree, are closed into this feature.
What a numeric literal becomes in each numeric type is the
[integers](../integers/README.md) (#1331) and [floats](../floats/README.md)
(#1028) features; this one says which type a literal gets.

## Rule

This rule explains the recorded result of every probe in this folder
(steps 1 to 3 of the loop). It keeps the first hypothesis, that a literal
takes its type from what is expected of it and otherwise from its
elements, and makes each part precise. The probes found that a list
literal with nothing expected is an `Array`, not a `List`, and that the
elements of a literal merge by one rule, shared with the conditional
expression.

1. **A literal's own type.** `1` is an `IntLiteral`, `1.5` a
   `FloatLiteral`, `"a"` a `StringLiteral`; `True` and `False` are `Bool`
   and `None` is `None`. An operation on literals of these kinds is exact
   and gives a literal again: `-1`, `1 << 3`, `10 ** 20`, `1 + 0.5`,
   `7 / 2` (the float literal 3.5), `"a" + "b"` and `"ab" * 3`
   (`w_lit_*`, `o_int_float`, `o_str_mul`). A comparison of literals
   gives a `Bool`, and chains (`o_compare_chain`). So
   `var a: Int8 = (1 << 70) >> 64` is 64 and
   `var b: Float32 = 10 ** 40 / 10 ** 39` is 10.0 (`o_big_then_small`).

2. **Nothing expected.** Where nothing is expected of it, as the value of
   `var x = …` or an argument of `print`, a literal takes its default
   type: an integer literal `Int`, its value reduced modulo 2^64
   (`var x = 2 ** 70` is 0), a float literal `Float64`, a string literal
   `String` (`w_var_*`, `o_var_big`, `o_var_big_float`, `s_types`). The
   variable keeps that type: `var x = 1` then `x = 2.5` is
   `violatedConstraint`, and `var x = 1.5` then `x = 2` stores 2.0
   (`e_assign_later*`).

3. **Merging the elements.** A list, set or dictionary literal with
   nothing expected, and a conditional expression `a if c else b`, give
   their parts one type, merged pairwise from the left
   (`w_var_list_*`, `w_var_ternary_*`, `m_*`; [ternary](../ternary/README.md),
   #1753, has the whole rule of the conditional expression):
   - two literals of one kind take their default type: `[1, 2]` has `Int`
     elements and `"a" if c else "bb"` is a `String`;
   - a literal beside a typed value takes that value's type, `[]`
     included: `[Int8(1), 2]` and `[1, Int8(2), 3]` have `Int8`
     elements, `[1, f, 2]` with `f` a `Float64` has `Float64` ones,
     `[ys.copy(), []]` is a list of lists (`i138`, `i760`);
   - an integer literal beside a float literal is an ambiguous merge,
     `typeMismatch`: `[1, 2.5]`, `{1, 2.5}`, `1 if c else 2.5`
     (`w_var_list_mixed`, `m_set_mixed`, `w_var_ternary_mixed`); two
     function values that each convert to the other are one too (`i936`);
   - two different types are `typeMismatch`, "not compatible":
     `[Int8(1), Int16(2)]`, `[1, True]`, `[1, "a"]`, `n if c else f`,
     and `[[1], [2, 3]]`, whose elements are arrays of two lengths
     (`w_var_list_nested`, `a_array_merge_size`);
   - an empty `[]` alone is `invalidType`, "cannot emit an empty list
     without a contextual type" (`w_var_list_empty`, `c_empty_list_if`).

   A tuple's elements do not merge: each takes its default type
   (`m_tuple_parts`, `w_var_tuple`).

4. **A list literal is an array.** With nothing expected, `[e1, …, en]`
   is an `Array[T, n]` of the merged type T. It reads and writes its
   elements, compares with `==` and `<`, takes `in`, `len`, `for` and
   `print` (`a_array_use`, `a_array_len`, `a_array_print`,
   `l_lit_eq_lit*`, `l_lit_lt_lit`, `l_lit_in`, `l_lit_index`,
   `l_lit_for_int`, `l_lit_len_simple`). It has no `+`, `append` or
   truth: `missingMethod` and `unknownAttribute` (`l_lit_add*`,
   `s_list`, `c_list_if`). It does not convert to a `List` implicitly
   (`a_array_to_list`, `a_array_arg`), but `List[T](xs)` builds one when
   its elements are T (`e_ctor_var`). A set literal is a `Set[T]` and a
   dictionary literal a `Dict[K, V]` (`w_var_set`, `w_var_dict`).

5. **Something expected.** A literal converts to the type expected of it
   by an annotation, a function's parameter, a return type, a field, an
   element store, `append`, or the other operand of an operator
   (`e_ann`, `e_ann_empty`, `e_arg`, `e_ret`, `e_field`, `e_setitem`,
   `e_append`, `a_list_arg_lit`):
   - an integer literal converts to any integer or float type, a float
     literal to any float type; a string literal to `String`;
   - a float literal given an integer type, even `2.0`, is
     `violatedConstraint`; an integer literal given `Bool` or `String`, a
     string literal given `Int`, or `Bool` given `Int`, is `typeMismatch`
     (`e_ann_*`, `l_int_add_float_lit`);
   - a list literal given `List[T]` converts each element to T, nested
     literals included, and `[]` is empty (`e_ann`, `e_ann_empty`);
   - beside a `List` operand, a list literal takes the `List`'s type, on
     either side of `==` and on the right of `+` and `+=`: `xs + [3]`,
     `xs += [3, 4]`, `[1, 2] == xs` (`l_add_lit`, `l_iadd_lit`,
     `l_eq_lit`, `l_typed_add_lit`, `l_float_add_int_lit`). On the left
     of `+` nothing is expected of it, and rule 4 applies (`l_lit_add`);
   - beside a typed number, a number literal takes its type
     (integers rule 8, floats rule 6). Beside a literal of the other
     kind, an integer literal compared with a float literal is
     `violatedConstraint` and `True == 1` is `typeMismatch`
     (`o_compare_int_float`, `o_compare_bool_int`, `o_compare_lit`);
     `True + 1` is `missingMethod` (`o_bool_arith`).

   The argument of `List[T](…)` has nothing expected of it: it is typed
   by rules 3 and 4 first, and then must fit. `List[Int8]([1, 2, 255])`
   and `List[List[Int]]([[1], [3]])` are `noMatchingInit`, while
   `List[Int8]([Int8(1), Int8(2)])` and `List[Float64]([1.5, 2.5])`
   build lists (`e_ctor*`). So is the argument of `len`
   (`l_lit_len_empty_elem`).

   In such an argument, and in one of `print`, the elements do not merge as in
   rule 3: each converts to the type that the first has of its own.
   `List[Float64]([1.5, 2])` and `List([ys.copy(), [3]])` build lists, and
   `print([List[Int](), [3]])` prints one (`lc_2`, `ll_13`, `ll_16`,
   `ll_18` to `ll_20`), while `List[Float64]([1, 2.5])` and
   `List[Int8]([1, Int8(2)])` are `noMatchingInit`, since the first is an `Int`
   (`ll_21` to `ll_23`). An element that does not convert has the error of
   its conversion (`ll_17`), and a place is copied, so one of a type without
   implicit copies is `implicitCopy` (`lc_13`). As the value of a variable the
   same literals are `typeMismatch` (`ll_1` to `ll_12`), and so are they in a
   loop or before a subscript (`ll_14`, `ll_15`).

   A number type and `Bool` have an initializer that takes a list literal of one
   value, at any depth: `Int([1])`, `Float32([[2]])` and `Bool([1])` convert what
   lies in it (`gb_1`, `gb_14`, `gc_16`, `gc_30`, `gc_35`). The value is a
   literal of a number, a `Bool` (`gb_23`, `gc_34`, `gc_39`) or, for a number type, a number of
   any type (`gc_37`, `ge_*`). A `Bool` in a literal converts to every number type, so
   `Float32([True])` is 1.0 (`gc_36`, `gd_3`), while `Float32(True)` is `violatedConstraint`
   (`gd_1`). With any other value in the literal the call is `noMatchingInit`
   (`gb_7`, `gb_29`, `gc_18`, `gc_40`, `ge_22` to `ge_26`), otherwise a float literal in it is
   `violatedConstraint` for a type of integers and for `Bool` (`gb_3`, `gb_15`, `gb_47`, `gc_17`),
   and then another number of elements is `noMatchingInit` (`gb_5`, `gb_6`, `gc_15`, `gc_21`).
   A variable that holds an array converts to nothing (`gc_22`).

   Where a `Bool` is only expected, a list literal never converts. One of literals of numbers
   alone, or of `Bool`s alone, is `noMatchingInit` (`fb_1`, `gb_9` to `gb_12`, `gb_49`, `gb_50`,
   `gc_2`, `gc_6`), as in a comparison with a `Bool` (`gb_48`, `gc_11`, `gd_9` to `gd_11`), and any other `typeMismatch`
   (`gb_39` to `gb_42`, `gc_3`, `gc_9`, `gd_12`, `gd_13`).

6. **Conditions.** As the condition of `if`, `while`, a conditional
   expression, `not`, `and` or `or`, a literal is tested for truth: an
   integer or float literal is true when it is not zero, a string literal
   when it is not empty (`c_int_if`, `c_int_while`, `c_float_if`,
   `c_float_while`, `c_str_if`, `c_str_while`, `c_not_int`,
   `c_ternary_int_cond`, `c_var_int_cond`). `None` and a list literal have
   no truth, `missingMethod` (`c_none_if`, `c_list_if`). `a and b` and
   `a or b` give one of the operands when the two merge to one type
   (rule 3): `1 and 2` is 2, `0.0 or 2.5` is 2.5, `"" or "x"` is `x`; when
   they do not, the result is a `Bool`: `1 and 2.5` is `True` (`c_and_int`, `c_or_float`, `c_and_mixed`),
   and so is `False or Int8(3)` (`o_or_typed`, `o_or_bool_of`). A
   `__bool__` that returns through an `out` parameter is used the same way
   (`i1255`, `bq_2`), and one whose `out` parameter is no `Bool` is
   `missingMethod` (`bq_1`). A method with an `out` result meets the
   requirement of a trait for that result, and the other way round, in the
   traits of the prelude too (`bt_*`).

The `w_` probes name a type by the compiler's message for storing a value
into `W`, a struct that nothing converts to: `w_lit_K` stores the literal
itself and `w_var_K` a variable holding it. Their class is always
`typeMismatch`; the type is in the recorded diagnostic.

## The model

The model agrees with 353 of the 354 probes. This folder's own
`behind.json` lists the other: a subscript of a literal whose elements merge
only for `print` (`ll_15`), which the model prints.

## Programs left out

`2.5 if c else n`, with `n` an `Int` and `c` a variable that is false, is
not recorded: the default build runs it and `-O0` rejects the arm
`2.5` given `Int`. It is kept in the project files under
`numbers/left-out/literal-types/`. It is D-0014's shape, a constraint in code that
a variable makes dead, and is case 5 of
[its draft](../../../docs/conformance/compiler-bugs/d0014.json).

With a condition known at compile time, `Int(True) if False else 5` prints `True`:
the literal takes the type of the argument that the branch not taken converts. With a
condition that the program computes it is 5. It is reported as
`issue-1598-constant-conditional`, and no probe holds one.

## Folded issues

- #138, Convert later literal elements to the first element's type in
  List[T]([...]), as the compiler does: `i138`
- #166, Compare two one-element literals as arrays, as the compiler does:
  `l_lit_eq_lit`, `l_lit_eq_lit_long`, `l_lit_lt_lit`
- #760, Type an untyped literal of a list transfer and a list literal: `i760`
- #936, Merge the types of a list literal of function values as the
  compiler does: `i936`
- #1255, Use a Bool returned through an out parameter of __bool__ in and
  and or: `i1255`
- #1428, Accept a list literal on the right of +, += and a compared list
  operation: `l_add_lit`, `l_iadd_lit`, `l_eq_lit`, `l_lit_add`
- #1511, Accept an integer literal as the condition of if and while:
  `c_int_if`, `c_int_while`, `c_ternary_int_cond`

The probes other than the folded examples were generated by a throwaway
script, kept in the project files under `numbers/`.
