# Feature: operators on a program's own types

A feature of the rule loop (#2047)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)):
what an operator means when an operand is a struct of the program.
[own-methods](../own-methods/README.md) has the other special methods, such
as `__call__`, and [own-iterators](../own-iterators/README.md) has loops.

What the model already had for `+ - * // %` and the comparisons is on
[semantics-operators.md](../../../docs/decisions/semantics-operators.md).
These probes cover every operator, methods with several versions, and
conversions. The feature combines with settled rules: the choice between
overloads ([variadic-overloads](../variadic-overloads/README.md), #1917),
implicit conversions ([implicit](../implicit/README.md)), the order of
operands ([operand-order](../operand-order/README.md), #1582) and
exclusivity.

## Rule

This rule explains the recorded result of every probe in this folder (steps
1 to 3 of the loop). The first hypothesis was that the reflected method is
used when the left operand's struct lacks the method. The probes widened it:
it is used whenever the call of the left one **cannot be resolved**, also
when that call is ambiguous.

1. **The methods.** All thirteen operators work alike (`fw_*`, `rf_*`).

   | Operator | Method | Reflected | In place |
   | --- | --- | --- | --- |
   | `+` `-` `*` | `__add__` `__sub__` `__mul__` | `__radd__` … | `__iadd__` … |
   | `/` `//` `%` | `__truediv__` `__floordiv__` `__mod__` | `__rtruediv__` … | `__itruediv__` … |
   | `**` `@` | `__pow__` `__matmul__` | `__rpow__` … | `__ipow__` … |
   | `<<` `>>` | `__lshift__` `__rshift__` | `__rlshift__` … | `__ilshift__` … |
   | `&` `\|` `^` | `__and__` `__or__` `__xor__` | `__rand__` … | `__iand__` … |

   - The comparisons reflect into each other: `<` into `__gt__`, `<=` into
     `__ge__`, `>` into `__lt__`, `>=` into `__le__`, `==` into `__eq__` and
     `!=` into `__ne__` (`rf_lt`, `rf_eq`). A method named `__rlt__` means
     nothing (`rfr_lt`).
   - `-a`, `+a` and `~a` call `__neg__`, `__pos__` and `__invert__`
     (`un_*`).
   - `a is b` and `a is not b` call `a.__is__(b)` and `a.__isnot__(b)`. They
     have no reflected form, and neither is made from the other (`is_op`,
     `is_only`, `is_refl`). `a is None` passes `None` (`is_none`).
2. **Which method.** `a op b` is decided in this order:
   1. The call `a.__op__(b)`, by the rule of overloads. If exactly one method
      wins, it is the operator (`fw_*`, `ov_exact`), also when it needs a
      conversion that the reflected one would not (`cv_or_refl`).
   2. Otherwise the call `b.__rop__(a)`, by the same rule, if exactly one
      wins: when `a` has no such method, when none of its methods fits
      (`misfit_*`, `ov_none_refl`), and when several fit equally well
      (`am_fwd_refl`).
   3. Otherwise the error is that of the first call, whatever was wrong with
      the second (`am_refl`, `am_refl_fwd_bad`).

   - Fitting is about types, bounds, `where` conditions and whether a `mut`
     parameter gets a place that can change: a temporary on the left of a
     `mut self` method goes to the reflected one (`mut_self_refl`,
     `mut_fwd_refl`, `am_where_refl`, `gen_bad_bound`). A variable of another
     type does not fit a `mut` parameter, though its value would convert
     (`mut_conv_*`).
   - It is **not** about what is found out later. A method that is chosen and
     then needs a copy that the type does not allow, raises where nothing
     may, or is given the same value twice is that error, though the
     reflected method would do (`var_self_place`, `am_copy_refl`,
     `am_raise_refl`, `am_alias`).
   - The left operand is never converted for `a.__op__`, but it is for
     `b.__rop__`, whose argument it is (`cv_left`, `cv_left_radd`).
   - Both operands may have the same struct: `a + a` with only `__radd__`
     calls it (`am_same_struct`).
   - The other operand may be of any type: a number, a string, a list, a
     tuple, a dictionary, `None` (`int_*`, `am_lit_list`, `am_tuple`,
     `am_dict`, `am_none`), or generic (`gen_rhs`, `gen_lhs`).
3. **What it means.** The operator is then that call, with nothing added: the
   operands are evaluated in the order of the text, also for a reflected
   method, and the result has the method's type, which may be anything, a
   reference or `None` included (`ret_ref`, `ret_none`, `eq_nonbool`). A
   method that raises raises there (`raises_op`).
   - A comparison that a chain, such as `a < b < c`, joins has its rule in
     [chains](../chains/README.md).
   - How tightly an operator binds is the same as for numbers
     (`am_prec_ok`).
4. **In place.** `a op= b` is the call `a.__iop__(b)` and nothing else. There
   is no reflected form and no way back to `a = a op b` (`in_no_*`,
   `in_rf_*`, `ia_fallback_no`), and a number on the left takes only what
   its own method takes (`ia_int_target`).
   - `a` must be a place that can change, whatever the convention of `self`:
     `immutablePlace` (`ia_readself`, `ia_temp`). `self` itself may be read,
     `mut`, `ref` or `var`. A `var self` changes a copy (`ia_varself`).
   - `a += a` is `argumentExclusivity`, unless the parameter is `var`, which
     takes a copy (`ia_self_arg`, `ia_self_arg_copy`, `ia_self_arg_var`).
   - A subscript with a getter and a setter is read, changed and written
     back (`ia_getset`).
5. **What a trait gives.** Declaring `Equatable` gives `!=` from `__eq__`, and
   an `__eq__` that compares the fields in order and stops at the first that
   differs (`eq_trait`, `eq_trait_def`, `eq_def_order`). `Comparable` gives
   the other three orders from `__lt__` (`cmp_trait`):

   | Operator | Is |
   | --- | --- |
   | `a > b` | `b < a` |
   | `a <= b` | `not (b < a)` |
   | `a >= b` | `not (a < b)` |

   `Identifiable` gives `is not` (`is_trait`). A method that the struct
   writes replaces the given one (`cmp_trait_ovr`). Without the trait nothing
   is given: `!=` with only `__eq__` is `missingMethod` (`eq_only`).
   - In generic code an operator needs a bound with its method, a reflected
     one included (`tr_op_req`, `tr_op_right`, `tr_iadd`, `tr_op_none`).
6. **Declarations.** The method of an operator takes two operands, `self`
   included, or one for `-a`, `+a` and `~a`: another number, a default value
   that would make it fit, or one that can only be named is `arityMismatch`
   (`default_param`, `am_kwname`). A `*` parameter counts as one
   (`variadic_op`). `__pow__` and `__ipow__` may have a third with a default
   (`pow_three`, `ia_all_forms`).

### Which error

7. | The call of the left method | Class |
   | --- | --- |
   | `a` has no such method | `missingMethod` (`no_*`, `misfit3_*`) |
   | it has one, which does not fit | `typeMismatch` (`misfit2_*`) |
   | it has several, and none fits | `noMatchingMethod` (`ov_none`) |
   | several fit equally well | `ambiguousCall` (`ov_amb`, `am_fwd_only`) |

   A number on the left has one method for most operators and several for
   `**`, and none for `@`, so the same table holds (`int_no_*`).
   An error inside `b` comes before a method that `a` lacks (`er_order_l`,
   `er_iadd_order`).
8. **No operator method is static**, but for the ones of `op=`: the declaration is
   `invalidDecorator`, used or not, once its number of operands is right (`static_op`,
   `lg_*`, `li_*`, `lj_*`). `__getitem__`, `__len__` and the other special methods may be
   static.

## How it was tested

Points 1, 2 and 7 were tested on random programs: two structs with up to
three versions of a method and of its reflected form, with read, `mut` and
`var` parameters, generic ones and types that convert, and operands that are
variables, parameters, temporaries and literals. The rule named the method
or the error in all 900. In one of them the first prediction was wrong
about the cost of a literal given to a `var` parameter that converts it: it
costs one, as a literal of the parameter's type does. That belongs to the
rule of overloads. 45 of the programs are `random_*`.

**A struct beside a vector or a number.** The struct decides, as beside any other type
(`wv_y*`): `v * x` is its `__mul__`, and `x + v`, for a vector `x`, its `__radd__`. Without such a
method the error is `missingMethod` for the struct on the left and `typeMismatch` for the
vector on the left. An error inside an operand comes first, the left one's before the
right one's, also when the operator has several declarations, and then `noMatchingMethod`
(`wv_u*`, `wv_y15`).

A generic `__call__` runs too when the value is in a field, `b.f(1)`, or is captured by a
closure (`generic_call_*`).

## Not recorded

- An error that has no class yet: a chain whose comparisons give a struct
  (`am_chain`).
- `==` from `Equatable` on a struct with a field that is not `Equatable` is
  an error without a reason or a line (`eq_def_unfit`).

## In the model

The model agrees with all 422 probes and with 2,800 random programs
that combine overloads, parameters in brackets, conventions and conversions.
The `ct_*` probes are programs with compile-time code, which resolves such
operators in another pass. A method whose `where` does not hold fits no
operands there (`ct_where`). A subscript types all its arguments before it
passes any, so an unknown name comes before an earlier argument of the wrong
type (`er_sub_order2`). `a += 1` as an argument is a syntax error (`ia_expr` in
`tests/parse`).
