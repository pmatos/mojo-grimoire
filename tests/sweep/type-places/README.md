# Feature: what may stand where a type does

A feature of the rule loop, part of the accepted syntax (#1600) and of the
class of each error (#1596)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). Which
names are types is the rule of [error-classes](../error-classes/README.md);
this one is about everything else that a program can write in such a place.

## Rule

1. **Any expression can stand where a type does.** It is computed when the
   program is compiled, so `x: 1 + 1` is read and is an error of its meaning.
   Only what is no expression at all is an error of syntax, such as a
   conditional without `else`.
2. **`A if c else B` picks a type.** `var x: Int if N > 2 else String` is an
   `Int` when the constant `N` is `3` (`t_if_*`). It can stand in parentheses,
   have another one in an arm (`t_nested_if`) and be the argument of another
   type (`t_if_elem`).
   - The condition is any value that converts to `Bool` at compile time, such as
     a number (`t_if_int_cond`). Whether a text is empty is not computed, so the
     type stays unknown (`c_str_cond`). A run-time variable is `valueAsType`
     (`t_if_dyn`).
   - Both arms must be types, whatever `c` is: a value in one is `valueAsType`
     (`t_if_mixed`).
   - The names are looked up in the condition first, then in `A`, then in `B`
     (`c_order_*`).
   - In a function with parameters in brackets, `Int if b else String` is a type
     of its own until `b` is known. Of it a program can use the traits that both
     arms have (`g_*`), and each call sees the type that it picks
     (`t_if_generic`).
3. **A value** is `valueAsType` where a type is declared (`t_sum`, `t_str`,
   `t_ctor`), and `typeMismatch` as an argument of another type
   (`t_opt_val`, `t_listctor`). An error inside the expression comes first
   (`t_unknown_sum`, `t_param_unknown_call`). `ref T` and `var y` are read and are
   `invalidType` (`t_ref`, `t_var`).
4. **Brackets after a name.** First their names are looked up (`a_*_unknown`),
   then their number is compared, and then each is compared with its parameter.
   - `List[]`, `List[A, B]`, `Array[A]` and `Dict[A]` are `arityMismatch`
     (`t_list_empty*`, `a_dict_one`).
   - A type or a function without parameters is `arityMismatch` before
     the names in the brackets are looked up (`t_int_one`, `a_int_br_unknown`,
     `a_fun_br`).
   - After `None`, a trait or a type parameter they are `notAList`
     (`a_none_br`, `a_trait_br`, `a_param_br`).
   - A comma may follow the last argument (`t_*_trail`).

5. **A type alone in an expression is a value**, of a type of its own,
   `AnyStruct[List[Int]]`. It may be left unused and compared (`l_expr_stmt`,
   `n_list_eq`). No variable can hold it (`typeAsValue`, `n_opt_var`), and
   it is no operand, argument or element of anything else (`l_expr_*`,
   `n_*`). This holds for `Int`, for `List[Int]` and for `List`, whose
   parameters nothing gives (`b_*`). `List == List` is `invalidType`
   (`b_list_eq`). An unknown name in the brackets comes first
   (`n_list_unknown`).
6. **A member of a type without its parameters.** One of the parameters, as in
   `Optional.T`, is `arityMismatch` (`b_opt_T`), and one that the type lacks
   `unknownAttribute`. A method can be called with its receiver as the first
   argument (`b_opt_method_call`).

## Probes

`t_*` put each form of an expression into each place of a type. `g_*` and
`c_*` have conditions that are not known or no `Bool`, `a_*` compare names,
number and kind of what the brackets hold, and `e_*` have such brackets in an
expression. `l_*` have types with brackets as parts of expressions, `n_*` as
values in each kind of statement, and `b_*` types without their parameters.

A conditional type without its `else` and a loop over `List, 1` are syntax errors, and
are in `tests/parse/type_places.cases.json`.

## Status

The model follows these points (`Parse/TypeExpression.lean`,
`Comptime/TypeExpressions.lean`, `Check/NamedValues.lean`). `behind.json` lists what it differs on:
brackets after a variable, a constant or a type parameter of the function
(`a_var_br`, `a_const_br`, `a_param_br`), wrong brackets in an expression
(`e_*`), a conditional type that is called (`t_expr_if_ctor`), and an unknown
name in an arm beside other errors (`c_order_4`), members of generic types
that are missing or methods (`b_*`), and a type that a `for` or an `if` takes
(`n_list_for`, `n_list_if`).
