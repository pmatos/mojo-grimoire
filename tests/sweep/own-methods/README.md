# Feature: special methods of a program's own types

A part of the feature of #2047
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)),
beside [own-operators](../own-operators/README.md) and
[own-iterators](../own-iterators/README.md): what `f(x)`, `g[i, j]`,
`g[a:b]`, `a.name`, `if a`, `len(a)`, `Int(a)` and a subscript's index mean
when the value is a struct of the program. Printing and hashing are not
here, `in` is in [in-operator](../in-operator/README.md) and `with` in
[with](../with/README.md).

## Rule

This rule explains the recorded result of every probe in this folder (steps
1 to 3 of the loop). The first hypothesis was that each form is short for a
call of its method. That held for the forms that are syntax. The forms that
are functions, such as `len(a)`, need a trait as well.

1. **Syntax is the call of the method**, with everything that a call of a
   method has: versions, conventions, keywords, defaults, `*` parameters,
   conversions and generic parameters.

   | Form | Call |
   | --- | --- |
   | `f(x, k=y)` | `f.__call__(x, k=y)` |
   | `f[p](x)` | `f.__call__[p](x)`, if `f` has no `__getitem__` |
   | `g[i, j]`, `g[k=i]`, `g[]` | `g.__getitem__(i, j)`, `(k=i)`, `()` |
   | `g[i, j] = v` | `g.__setitem__(i, j, v)` |
   | `g[a:b:c]` | `g.__getitem__(Slice(a, b, c))` |
   | `a.name`, if `a` has no such member | `a.__getattr__("name")` |
   | `a.name = v` | `a.__setattr__("name", v)` |
   | `if a`, `while a`, `not a`, `x if a else y` | `a.__bool__()` |

2. **Calls.** What is called may be a variable, a parameter, a field, an
   element, a part of a tuple, or the result of another call (`ca_field`,
   `ca_elem`, `ca_tuple`, `ca_temp`, `ca_curry`).
   - A static `__call__` works on a value (`ca_static`), while `F(5)` is
     still the constructor (`ca_static_type`).
   - `mut self` needs a place that can change (`ca_mut_temp`), and `var self`
     takes a copy of a place (`ca_varself_copy`).
   - `f[3](4)` gives `__call__` its parameter (`ca_param`), but a struct with
     a `__getitem__` is subscripted first (`ca_param_getitem`,
     `ca_getitem_call`).
   - A struct with `__call__` is not a function: it cannot be given where a
     `def(Int) -> Int` is expected. A trait with `__call__` is the way
     (`ca_trait`).
3. **Subscripts.** Any number of indices, by position or by name, `*`
   parameters and versions of the method (`gi_two`, `gi_kw`, `gi_variadic`,
   `gi_ov`, `gi_empty`).
   - `g[(1, 2)]` is one index, a tuple, and `g[1, 2]` two (`gi_tuple`).
   - A slice may stand beside other indices and be given by keyword
     (`gi_slice_two`, `sl_two`, `sl_kw`, `sl_var`), and `g[a:b,]` is `g[a:b]`
     (`sl_trailing`). Each part left out is `None` (`gi_slice`). A getter or a
     setter for slices stands beside those for other indices (`ct_slice_*`).
   - A method that takes a `ContiguousSlice` gets the slices without a step, or with
     the step `None`, and one that takes a `StridedSlice` the others
     (`gi_slice_kinds2`, `ct_plain`, `ct_set`). Of the three types of slices none
     converts to another (`ct_field`, `ct_conv`), and with a `Slice` beside the two
     the call is ambiguous (`sl_all_three`). A `StridedSlice` does not show its
     parts (`sl_contig`).
   - `s.indices(n)` gives the start, the end and the step for a value of the length
     `n`: a negative one counts from the end, and one outside the value is the
     nearest inside it, from 0 to `n`, or from -1 to `n - 1` for a negative step
     (`si_*`, `sl_contig_indices`).
   - A slice that fits no parameter is `typeMismatch`, also one with a part that is no
     number (`gi_slice_none`, `gi_slice_bad`, `sl_bad_*`), and `noMatchingInit` where only
     a `StridedSlice` is taken and it has no step (`sm_t_c`, `sn_e`).
   - `a:b` may be a `Slice` or a `ContiguousSlice`, and `a:b:c` a `Slice` or a
     `StridedSlice`. The getter that fits decides, with its other indices too (`sm_*`,
     `sn_a`, `sn_b`), and so does the setter with the value that it takes (`so_*`). A
     getter for each of the two types that a slice may be is `ambiguousCall`, since
     neither is a better fit (`sm_cs_c`, `sm_st_s`, `sm_sct_*`).
   - `__getitem_param__[i: Int]` takes the index as a parameter, known at
     compile time (`gi_param_set`, `gp_a`). `__getitem__[i: Int]` does not
     (`gi_param`). There is no such setter: a store needs a reference from the getter
     (`gp_c`, `gp_h`).
   - An index of a list, an array, a view, a text or `range` may be a value of a type that
     declares `Indexer`. The library calls `__mlir_index__` twice for an element of a list,
     an array or a view, once for the test of the bounds, and once for a text and
     for `range` (`iq_places`, `ir_a`, `ir_d`). The method without the trait does not
     fit (`iq_no_trait`), nor does a floating-point number (`jf_a`).
   - In a store, `v` must first fit what the getter gives, though the setter
     takes another type (`gi_set_val_type`, `gi_set_val_type_ov`).
4. **Attributes.** A member that exists always wins (`ga_real_wins`,
   `ga_set_real`). The name is a string literal, so the parameter may be a
   `String`, a `StringSpan`, a `StringLiteral` or generic, and not an `Int`
   (`gt_attr_sl`, `ga_literal_type`, `ga_generic`, `ga_int_name`).
   `__getattr_param__[name: StaticString]` takes it as a parameter
   (`ga_param`).
   - It works inside the struct, through a field and through a bound of a
     trait that has the method (`ga_inside`, `ga_nested`,
     `la_getattr_trait`).
   - `A.x`, on the type, asks a static `__getattr__` (`lb_c`, `ld_a`, `lf_i`). Any other
     one takes the type for `self`, which is `typeMismatch` (`ga_type`, `ld_h`).
   - It does not make methods for operators: `a + 2` with a `__getattr__` is
     `missingMethod` (`lf_b`). `a.f(3)` calls what `a.f` gives (`gt_method`,
     `ga_call_missing`), and so does `a.__add__(3)` when the struct has no such method,
     not even from a trait (`ga_dunder`, `lf_a`, `lf_h`, `lf_j`).
5. **A getter with a setter is a place.** A struct with both `__getitem__` and
   `__setitem__`, or both `__getattr__` and `__setattr__`, has a **late**
   place, by the rule of
   [struct-subscripts](../struct-subscripts/README.md): the indices are
   evaluated in order, and the getter runs when the operation reads its
   operands, after a later operand that changes the value (`la_two_getset`,
   `la_slice_getset`, `la_attr_getset`). With a getter alone the call stands
   where it is written (`la_attr_get`, `la_slice_get`).
   - `op=`, a method that changes the value and a `mut` argument read it,
     change it and write it back (`gi_two_set`, `ga_set_order`,
     `la_getter_iadd`, `la_method_through`, `la_mutarg_ok`,
     `la_two_mutarg`).
   - `op=` evaluates the indices once and in order, then the operand, then calls the
     getter and the setter, each chosen by its own arguments: the setter by the
     type of what the operator gives (`st_e`, `st_g`, `st_h`, `su_a`).
   - A getter that returns a reference can be stored through, and then the
     setter is only used by `=` (`ga_ref`, `ga_ref_set`, `gi_empty_ref`).
   - A getter alone that gives a value cannot be stored to:
     `immutablePlace` (`gt_getonly_set`). A setter alone is an error, even
     to store (`gi_set_only`, `gt_setonly`), and also when the struct is an element that
     another getter gives (`elem_e*`).
   - In a chain, `a = r[g(1)] = q[g(2)] = f(5)`, a getter that returns a reference runs once
     for its target, before the value and in the order of the text: `g(1)` and the getter of `r`,
     `g(2)` and that of `q`, then `f` (`chain_c1`, `chain_c8`, `chain_c13`, `chain_w*`). A
     target with a setter has the value `None` (`chain_c5`, `chain_c9`).
6. **Conditions** need only the method (`bo_if_ok`), which may be `mut self`,
   raise, or return through `out` (`bo_mut`, `bo_raises`, `bo_out`). What was
   made for the condition dies after it, before the branch runs
   (`bo_ternary_eval`, `bo_while_temp`).
   - The result must be a `Bool`: another struct with a `__bool__` is
     `missingMethod` (`bo_int_result`, `bo_struct_result`). `not a` applies
     `not` to whatever it gives (`bo_int_not`).
   - `__len__` does not make a condition (`bo_len_only`).
   - A value is never converted to a `Bool` variable, argument or result
     (`bo_var_bool`, `bo_arg_bool`, `bo_ret_bool`).
7. **Functions need the trait.** Without it the call does not fit, though the
   method is there (`ln_noconf`, `bo_noconf_ctor`, `in_noconf`,
   `mt_pow_none`).

   | Call | Trait | Method |
   | --- | --- | --- |
   | `len(a)` | `Sized`, `SizedRaising` | `__len__` |
   | `Bool(a)`, `any`, `all` of a list | `Boolable` | `__bool__` |
   | `Int(a)`, `UInt(a)`, `Int8(a)` … | `Intable`, `IntableRaising` | `__int__` |
   | `Float64(a)` | `Floatable`, `FloatableRaising` | `__float__` |
   | the index of a list | `Indexer` | `__mlir_index__` |
   | `round`, `divmod` | `Roundable`, `DivModable` | `__round__`, `__divmod__` |
   | `ceil`, `floor`, `trunc`, `ceildiv` | `Ceilable`, `Floorable`, `Truncable`, `CeilDivable` | `__ceil__`, … (`mt_a` to `mt_j`) |

   - The method must be the trait's: a `mut self`, another result or a method
     that raises under a trait that does not is `traitConformance`
     (`ln_mut`, `ln_uint`, `ln_sized_raises`). Its result is used as it is,
     a negative length too (`ln_neg`).
   - `Float32(a)` has no trait (`fl_32`). `Int(a)` does not take an
     `Indexer`, and `__index__` means nothing (`ix_int`, `ix_noconf`).
   - `DivModable` and the traits of `ceil`, `floor` and `trunc`
     must be imported from `std.math` (`mt_divmod`, `dv_divmod`, `dv_ceil`). A value of
     a `DivModable` type parameter can be moved and copied, but not destroyed; one of the
     others can do none of that (`dx_*`).
   - A tuple may name elements that cannot be moved, in the type of an argument, a result
     or a requirement of a trait (`dw_a`, `dy_m`): only making one needs more.
8. **At compile time** all of this holds for a constant and for a parameter in brackets
   that stands for a value: its operators, calls, subscripts and conditions call the
   methods (`ct_op`, `iq_*`, `ir_*`).
9. **A method named without a call** is no value (`nm_*`): `unsupportedBoundMethod`, or
   `ambiguousCall` when the struct has several of that name. A struct with parameters does not
   differ, nor do a type parameter, a static method and a method that a trait gives, such as
   `copy`. An argument `s.m` is a `typeMismatch`, and `s.m = 3` an `immutablePlace`.

9. **Several methods of one name** (`co_*`). The language gives a conversion, `len`, a condition or a copy
   the receiver alone. So it takes the declaration that needs nothing else, wherever this one stands
   (`co_int_*`, `co_len_*`, `co_abs_*`, `co_str_*`), also beside static ones and ones with parameters in
   brackets (`co_ig_*`). A call by name chooses among all (`co_int_two_words`).
   - The trait asks for that declaration: without it the struct does not conform
     (`co_len_none`), and a default value does not stand in for it (`co_len_default`).
   - `__bool__`, `__neg__` and `__invert__` take one operand, so no other declaration of them is
     allowed (`co_bool_*`, `co_neg_*`).
   - `a in s` chooses by the type of `a`, as any call does, and runs `a` before `s`
     (`co_contains`, `co_in_*`).
   - A `copy` that takes an argument stands beside the one that `Copyable` gives, and does not
     hide it: `s.copy()` still makes the plain copy (`co_ci_*`, `co_copy_implicit`). If the own one could
     take no argument too, `s.copy()` is `ambiguousCall` (`co_ci_default`, `co_cd_user`).

### Which error

10. | The error | Class |
   | --- | --- |
   | no `__call__`, no `__bool__` | `missingMethod` (`ca_none`, `bo_mlir`) |
   | no `__getitem__` and no `__setitem__` | `gi_none`, `gi_none_set` |
   | too few or too many arguments or indices | `arityMismatch` (`ca_arity`, `gi_three`) |
   | an argument of another type | `typeMismatch` (`ca_one_bad`) |
   | `len` without the trait | `noMatchingFunction` (`ln_noconf`) |
   | a constructor without the trait | `noMatchingInit` (`bo_noconf_ctor`) |
   | the method raises where nothing may | as for any call (`ca_*`, `ln_raising_noh`) |

   A wrong argument comes before a missing `__call__` or a misfit
   (`er_call_order` in own-operators), but a struct without subscripts is
   reported before its index is looked at (`er_sub_order` there), and a
   missing `__bool__` before the branch (`er_if_order` there).

## How it was tested

240 random programs used these forms on a struct whose methods had random
conventions, parameters and results, nested in each other, over variables,
temporaries and calls. Each ran beside the same program with the methods
called by name. The two printed the same, or were rejected for the same
reason, in all 240. 30 are `random_*`. The struct had no setter, since a late
place is not that call (point 5).

## Not recorded

Errors that have no class yet:

| Program | The compiler's first error |
| --- | --- |
| a call that fits none of several `__call__` (`ca_ov_none`) | `no matching value in call to '__call__'` |
| a `__setattr__` alone (`gt_setonly`) | `has '__setattr__' but no '__getattr__' method` |
| a value with `__call__` as a function (`ca_arg_fn`) | `parameter '_Self' has 'def(Int) -> Int' type` |

`del g[i]` is not a statement (`gi_del`).

## In the model

The model agrees with 812 of the 822 probes and [behind.json](behind.json) lists the
other 10 under the issues that they wait for:

- a list sliced by a `ContiguousSlice` (`sl_contig_make`, #1329);
- the death of the two bounds of a `range` (`iq_places`, #1592: here each dies before the
  next is made);
- `del` (`gi_del`) and a chain that takes the value of an element apart (`chain_k12`, #1600);
- `in` with a `__contains__` that has parameters in brackets (`co_ig_in*`, #1329), and a static `copy()`
  beside the plain copy (`co_ci_static0`, #1594);
- the class of some errors (`ct_for`, `ja_attr`, `ln_mut`, #1596).
