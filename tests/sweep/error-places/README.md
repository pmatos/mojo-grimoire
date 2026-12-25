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
2. **The origin of a parameter** knows only the parameters before it (`pr_later`). Its
   error comes after that of the parameter's type (`pr_type_same`), and before those of the
   next parameter (`pr_type_after`).

### Operands

3. **`a op b` where `b` fits no overload** is `typeMismatch` before a copy of `b` that
   could not be made (`op_int_list_*`). An index that a number takes is the same (`ks*`).
4. **`x ** y`** of a number `x` and a `y` that is none is `noMatchingMethod` (`pw_*`), and `x **= y` a
   `typeMismatch` (`pw_aug`).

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
11. **The list of traits of a struct** that names the struct itself, or a trait that leads back
    to itself, is `recursiveStruct`, a type there `traitConformance`, and a generic type without its arguments
    `invalidType` (`b_conf_*`).

### Results named `out`

12. **`out r: T` without a value at the end**: `uninitializedUse` for a type that is passed in
    registers, such as a number, a `StaticString`, a tuple of these or a struct that is
    `RegisterPassable`, when the function cannot raise, and `uninitializedAtExit` for any other
    (`out_*`, `o_*`). A part that is missing is named after the same rule.

## Status

The model follows these points (`Check/TypeNames.lean`, `Check/Signature.lean`,
`Check/Shape.lean`, `Check/Exit.lean`, `Comptime/TypeExpressions.lean`). `behind.json` lists
what it leaves out: methods of the library's types assigned to or read without a call
(`n1_*append*`, `n1_str_method_assign`), members of `List` in a type place (`t_list*_zz`), and single
programs of points 1, 3, 4, 7 and 11.
