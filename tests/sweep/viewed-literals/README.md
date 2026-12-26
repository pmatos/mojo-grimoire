# Feature: list literals passed as views

A part of the views of a list (#1225)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). Which
literals fit a view is in [view-types](../view-types/README.md), and the order in
which a call reads its operands in
[operand-order](../operand-order/README.md).

## Rule

A parameter `s: Span[T, _]` takes a list literal, `f([a, b])`.

1. **The list is made late.** The elements are evaluated in their turn, but
   the places among them are read, and the list is made, once every argument is
   evaluated, as for a parameter of type `List[T]`. So `f([x], up(x))` shows the
   changed `x` (`ll_method`, `ll_init`, `ll_nested_two`), also through another
   name of it (`ll_ref2`, `ll_mutspan`), and `f([t], eat(t^))` is
   `uninitializedUse` (`ll_ic_eat`). An operator or a call among the elements
   gives its value before (`ll_neg`, `ll_len`). A view written by hand,
   `f(Span([x]), up(x))` or `f([x][:], up(x))`, is a call, which makes its list
   in its turn and shows the old `x` (`sp_*`).
2. **The kind of call does not matter**: a method, an initializer, a subscript,
   a call operator, an overload, a generic function, a `var` parameter
   (`ll_*`), and a call that gives a view or a reference into the list (`lr_*`).
3. **At its last use a variable moves into the list** and no copy is made, as
   in any literal (`ll_ic_last`), also when a variable keeps what the call
   gives (`lk_*`, `lr_keep`). The list dies after the call, or after the last
   use of what the call gives.
4. **A literal of literals** is a list of lists for a `Span[List[T], _]`. The
   literals must have the same lengths, at every depth, as each is an array
   while the elements get one type: `[[1], [2]]` fits and `[[1, 2], [3]]` is
   `typeMismatch` (`in_2_1`, `in_3d`). After a first element that is a list,
   literals of any length fit, the empty one too (`in_v`, `in_l4`, `in_l5`),
   but none does before it (`in_v2`, `in_l3`).
5. **Inner elements** have the type of the list's elements, or are literals of
   numbers or strings that become one (`in_fl_i`, `in_f12`, `in_s`). A variable
   does not convert: `[[x]]` with an `Int` is no `Span[List[Float64], _]`
   (`in_f_v`).

## Probes

`arguments` holds kinds of calls, elements and later arguments (`ll_`),
`results` calls whose result points into the list (`lr_`), `kept` variables that
keep it (`lk_`), `written` views written by hand (`sp_`), and `nested` literals of literals (`in_`).

## Left

The model agrees with all 163 probes. That a function with a parameter
`Span[T, _]` is no value, `var h = f` (`ll_fnval`), is a rule of
[function values](../function-references/README.md).
