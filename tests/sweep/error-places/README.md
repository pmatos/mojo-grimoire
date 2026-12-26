# Feature: the class of each error in the rarer places

A feature of the rule loop, the rest of the classes of errors (#1596)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). It completes the
rule of [error-classes](../error-classes/README.md): what the name `N` denotes, asked of
the places that rule leaves out.

## Rule

### Origins

1. **A name in the origin of a reference**, `ref[o] T`, must be a parameter or a variable,
   or a place in one. A name that nothing declares is `unknownVariable`, also a field without
   `self.` (`or_undecl*`, `or_method_field`), an overloaded function `ambiguousCall` (`pr_over`), and a
   constant, a type, a trait, a parameter in brackets and any other function
   `escapingReference` (`or_*`, `oo_*`).
   Parentheses change nothing, and any index of a place names all its elements. Any other
   expression is a value without a place in memory, `escapingReference`, but a name in it
   that nothing declares, and a member that its type lacks, comes first (`origin_value_*`,
   `origin_param_*`, `origin_method_*`). The compiler crashes on `ref[xs^]`
   ([record](../../../docs/conformance/compiler-bugs/issue-1596-origin-transfer-crash.json)).
2. **The origin of a parameter** knows only the parameters before it (`pr_later`). Its
   error comes after that of the parameter's type (`pr_type_same`), and before those of the
   next parameter (`pr_type_after`).

### Operands

3. **`a op b` where `b` fits no overload** is `typeMismatch` before a copy of `b` that
   could not be made (`op_int_list_*`). An index that a number takes is the same, read or
   written (`ks*`, `number_index_*`).
4. **`x ** y`** of a number `x` and a `y` that is none is `noMatchingMethod` (`pw_*`). `x **= y`
   takes only an `Int`, also when `x` is a `Float64` or a vector: a `y` of any other type, a
   `UInt8` and a `Float64` among them, is a `typeMismatch`, and a float literal
   `violatedConstraint`, which comes when the function is built, so after every error of
   types (`pw_aug`, `in_place_*`). The method `x.__ipow__(y)` is the same.

### The struct around

5. **`Self` as a value** is the name of the struct (`q_self_*` as `q_S_*`): printed,
   returned, assigned to or subscripted, each has the error that the name has.
6. **A free function named as an operator in place**, `__iadd__`, is checked as the method
   is: two operands, else `arityMismatch`, and no result, else `invalidReturn` (`n1_iadd_*`,
   `n1_isub_free`). One named as another operator is `notAMethod` (`n1_add_free`).
7. **`__new__` is no method**: its first parameter without a type is `invalidType`, and else
   it is `invalidSelf` (`t_new_*`, `n1_new_*`).
8. **A member of a type in a type place**, `S.x`: a member that the type lacks is
   `unknownAttribute`, a field `unknownVariable`, a method `valueAsType` (`t_*`).

### Arguments in brackets

9. **A value where a type must be given**, a constant, a literal, a parameter or a
   trait: `typeMismatch` (`b_const_*`, `b_value_param*`). A name in an expression that nothing
   declares comes first (`b_unk_*`, `b_sum_unknown_right`, `e1`, `e2`).
10. **A member of a generic type without its arguments**, `Dict.x`: `K` and `V` are
    `arityMismatch`, and any other name `unknownAttribute` (`d*`).
11. **The list of traits of a struct or a trait** that names the struct itself, or a trait
    that leads back to itself, is `recursiveStruct`, a type there, with its arguments if it
    takes any, `traitConformance`, and a generic type without them `invalidType`
    (`b_conf_*`). A trait with arguments is `notAList`, and a value `valueAsType`, after a name
    that nothing declares, except in a tuple. The first wrong entry of the list counts. An entry with an operator, such as
    `A & B` of which one is no trait, has the error of the operator (point 12), and is a value if
    there is none (`listed_*`, `bound_*`, `tl_*`, `op_*`).

### Operators on types and traits

12. **The name of a type or a trait as an operand** is a value of a type of its own. This holds in
    a function (`tv_*`, `tw_*`), a constant (`ct_*`), a bound (`bd_*`), a subscript (`sb_*`)
    and a list of traits.
    - Traits joined by `&` are a trait again, and `==` and `!=` compare two types. A trait
      has no other operator, `missingMethod`.
    - A type whose values lack the operator is `missingMethod`. If its values have it, the type is no such
      value, `typeMismatch`, or `noMatchingMethod` when the operator has several forms: `==` of a
      `String` or an `Optional`, and `**` of a number. `==` on a generic type without its arguments is
      `invalidType`.
    - After a number, the name fits none of the forms of the operator, `noMatchingMethod`. A
      `Bool`, and a decimal number before `&`, `|`, `^`, `<<` or `>>`, have one form, `typeMismatch`.
    - `x in T` asks `T` for its elements, so what `x` is does not matter.
    - The left operand is read first, and a name that nothing declares comes before the operator.

### Results named `out`

13. **`out r: T` without a value at the end**: `uninitializedUse` for a type that is passed in
    registers, such as a number, a `StaticString`, a tuple of these or a struct that is
    `RegisterPassable`, when the function cannot raise, and `uninitializedAtExit` for any other
    (`out_*`, `o_*`). A part that is missing is named after the same rule.

## Status

The model follows these points (`Check/TypeNames.lean`, `Check/Signature.lean`,
`Check/Shape.lean`, `Check/Exit.lean`, `Check/ListedOperators.lean`, `Comptime/TypeExpressions.lean`). `behind.json` lists
what it leaves out: methods of the library's types assigned to or read without a call
(`n1_*append*`, `n1_str_method_assign`), members of `List` in a type place (`t_list*_zz`), the
operators of traits and types in a list of traits, members that a type lacks in the
expression of an origin, and single programs of points 1, 7 and 11.
