# Feature: inline MLIR on index values

A feature of the rule loop (#2505)
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the type
`__mlir_type.index`, the operations of the `index` dialect through `__mlir_op`, and
constants of that type through `__mlir_attr`. It combines with the trait `Indexer`
([own-methods](../own-methods/README.md)), evaluation order
([operand-order](../operand-order/)), functions held in lists
([function-references](../function-references/README.md)) and functions that the
compiler evaluates itself ([builtin-inline](../builtin-inline/README.md)).

The first hypothesis was that an operation is a call of a function on two `Int`, and an
index a struct that holds one. The probes broke it in three places: an operation reads its
operands **in place**, not late as a call does; a loop variable over a list of indices
**is no index**; and `index.ceildivs` has the wrong sign for the smallest dividend.

## Rule

1. **The type.** `__mlir_type.index` is a type like any other: of a variable, a field, a
   parameter, a result, an argument in brackets, an error, a constant of a type (`fd_*`,
   `vl_*`, `ct_param`, `ty_raises`, `us_static`). A name may stand for it
   (`ty_aliaslocal`, `ct_alias`, `mo_alias`). `` __mlir_type.`index` `` and
   ``__mlir_type[`in`, `dex`]`` are the same type (`ty_tick`, `ty_brk*`), with no space in
   the backticks (`ty_lower`).
2. **Its values** are copied and moved as a number is: `x^` leaves `x` usable
   (`vl_transfer_use`), and a use before the first store is an error (`vl_uninit2`). It has
   no members, no operators and no initializer: `x.foo` and `x.copy()` are
   `unknownAttribute`, `x + x`, `x == x`, `x()` and `if x` `missingMethod`, `x[0]`
   `notAList`, `__mlir_type.index()` `noMatchingInit` (`us_op_*`, `us_ifidx`, `vl_dotcopy`,
   `us_noinit_ctor`).
3. **As a type argument** it is `Copyable`, `ImplicitlyCopyable`, `Movable` and
   `TrivialRegisterPassable`, and nothing else: no `Writable`, `Equatable`, `Hashable`,
   `Defaultable`, `Boolable` (`gn_*`, `us_print`, `us_eqgen`, `us_defaultinit`,
   `ty_dict_key`). There `x.copy()` works (`gn_copyable`). `conforms_to` in an expression
   says `False` of `Copyable` too (`us_conforms`), but `True` of `Copyable` for a type
   parameter (`gn_comptime_eq`). A struct with such a field derives what the field
   allows (`fd_wise`, `fd_regpass`, `fd_eq`, `fd_writable`, `fd_hash`).
4. **Conversions.** There is none, in either direction (`cv_*`, `ct_param_lit`,
   `us_pass_Int_param`, `us_dunder_getter_int`). Only `n.__mlir_index__()` gives an index
   and `Int(mlir_value=x)` an `Int`, both keeping the 64 bits (`us_roundtrip`).
   `__mlir_index__` is a method of every integer of one lane and of an integer literal;
   of a float it is `violatedConstraint`, of two lanes `typeMismatch`, and `Bool` and a
   text have none (`du_*`). A struct may declare it, with any result unless it is an
   `Indexer` (`ow_*`). Only `Int` takes `mlir_value`, alone, by name, and only an index
   (`mv_*`).
5. **Constants.** `` __mlir_attr.`N:index` `` is a value of the type (`is_attr`), at compile
   time too (`ct_global_ann`). `N` is decimal or `0x…`, with a `-` before it; spaces are
   free, and leading zeros mean nothing (`at_lead0`, `cn_hex`, `at_negsp`). It must fit 64
   signed bits, also in base 16, and `-0` is an error (`cn_over*`, `cn_minover`,
   `at_hexmax`, `at_neg0`). What follows a whole attribute is ignored (`at_trail`,
   `at_comment`): so `1_000:index` is `1`, with no type, which is an `i64`, no index (`at_under`,
   `at_expr`, `at_exp`, `at_bin`, `at_hexcase`). `` __mlir_attr[a, `:index`] `` joins texts
   and constants of the type (`at_brk*`), a parameter in brackets included (`cn_p_attrb`). A
   variable there is `valueAsType` (`at_brkdyn`).
6. **Operations.** `` __mlir_op.`index.OP`(a, b) `` for the names in the table below. It is an
   expression, and as a statement its value is dropped (`us_statement`). With no call it is a
   value of the type of `None` (`on_bare`, `on_index`, `cn_nocall`), so it has no other name
   (`on_var`, `on_alias`).
7. **Operands** are read from left to right, each where it stands: a variable, a field, an
   element or a getter's result is read before the next operand runs (`us_order_late`,
   `us_field_late`, `us_listidx_late`, `us_order_getter_late`), unlike an argument of a
   function (`us_call_late`). What an operand uses last dies before the next one
   runs (`us_dtor`, `us_dtor_temp`, `us_dtor_last`, `us_raise_mid`).
8. **Attributes** stand in brackets, by name. `value=` of `index.constant` is an index
   constant known where it is written: `` __mlir_attr.`3:index` ``, or `k.__mlir_index__()` of a
   constant `k` (`cn_p_ctval`, `cn_p_sum`, `cn_p_global`). A parameter in brackets or the
   variable of a `comptime for` is an error, also in a function never called (`cn_param*`,
   `cn_p_*`), and so is a variable (`cn_var`). `_type=__mlir_type.index` may be added
   to any operation (`rt_index`, `cn_type`, `wr_type_alias`). `_properties=` gives the same
   constant (`cn_props`).
9. **At compile time** an operation is no constant where it stands (`valueAsType`:
   `ct_direct_op`, `ct_param_op`, `ct_default_op`), but a function that holds one may run there
   (`ct_fn_*`, `ct_call`, `ct_param_call`). `index.sizeof` fails there (`ct_fn_sizeof`).
   Functions with `@always_inline("builtin")` may hold operations and constants (`bi_*`).
10. **Loops.** The variable of a `for` over a list, an array, a `Span`, an `Optional`, the
    values or items of a dictionary, `zip` or `enumerate`, and what `next` gives, has a type
    that wraps the index. It converts to nothing, and nothing converts to it (`typeMismatch`:
    `it_*`), as for a list of functions. `rebind[__mlir_type.index](x)` gives the index
    (`it_rebind`). An element by its number, `pop`, `reversed`, `*args` and an iterator of
    the program give the index itself (`it_range`, `it_pop`, `it_reversed`, `it_variadic`,
    `us_iter`).

## Operations

All work on 64 bits. `u` reads them as an unsigned number, `s` as a signed one.

| Operations | Result |
| ---------- | ------ |
| `add`, `sub`, `mul` | wrap |
| `divs`, `rems` | rounded towards zero; the remainder has the sign of the dividend |
| `divu`, `remu` | of the unsigned numbers |
| `floordivs`, `ceildivs`, `ceildivu` | rounded down, up, and up of the unsigned numbers |
| `maxs`, `maxu`, `mins`, `minu` | the larger or smaller, signed or unsigned |
| `and`, `or`, `xor` | bit by bit |
| `shl`, `shrs`, `shru` | shift by 0 to 63; `shrs` copies the sign, `shru` fills with zeros |
| `constant` | the attribute `value`, no operand |
| `sizeof` | 64, no operand |

`op_OP` runs each on a table of edge values known only at run time, and `op_OP_const` on
constants. The other four operations, `cmp`, `bool.constant`, `casts` and `castu`, have a result
or an operand of another type ([below](#outside-the-subset)); from `index` to `index` a cast is
`typeMismatch` (`ca_s_ii`, `ca_u_ii`). The dialect has no `div`, `max`, `neg` or
`floordivu` (`on_*`).

**Undefined at run time**, so not recorded: a division by zero, the smallest index divided by
-1, a shift by a number outside 0 to 63. The program stops or prints what was in memory, and
the levels differ. At compile time these have a meaning: a division by zero is
`failedEvaluation` (`ct_div_zero`, `ct_ceilu_zero`, `ct_remu_zero`), the smallest index by -1
wraps (`ct_div_overflow`), and a shift past the width gives 0, or -1 for `shrs` of a negative
number (`ct_shift_past`).

**Two likely bugs of the compiler**
([ceildivs](../../../docs/conformance/compiler-bugs/issue-2505-ceildivs-min.json),
[the stop](../../../docs/conformance/compiler-bugs/issue-2505-division-trap.json)):

- `ceildivs` of the smallest index by a positive number has the wrong sign, for
  constants and at run time (`op_ceildivs_min`), but not at compile time (`ct_ceil`). It
  computes `-(-a / b)`, and `-a` wraps. LLVM fixed it on 2026-12-11.
- `floordivs` of -9223372036854775807 by -1 and `ceildivs` of 9223372036854775807 by -1
  stop the program, though the results fit. The tables leave these out. At compile time
  both are right (`ct_div_overflow`).

## Errors

They come with the errors of types, also in a function never called (`er_unusedfn`,
`er_dead`), in the order of the statements (`er_stmt_*`, `er_fnorder*`), before any error of
paths (`er_flow`, `er_uninit`). For one operation, in this order:

1. an error inside an attribute (`er_attr_unknown`, `er_attr_bad_operand`,
   `er_attr_var_operand`, `er_type_operand`), or an attribute with no name
   (`er_attr_two_unnamed`);
2. the operands from the left, each with the first error of these: it is given by name or with
   `*` (`unexpectedKeyword`: `wr_keyword`, `wr_star`, `er_keyword_unknown`), it holds an error
   (`er_type_unknown`, `er_opunk_operand`, `er_inner_first`), it is a variable that cannot be
   copied (`implicitCopy`: `wr_noncopy*`, `er_generic`), or it is no value in a register, such as a
   `String`, a list, a struct that is not `RegisterPassable`, or a type (`typeMismatch`:
   `wr_mem_*`, `wr_attr_mem`, `er_keyword_mem`);
3. a `_type` that is no type (`valueAsType`: `wr_type_notype`, `er_type_value_operand`);
4. an operation that does not exist (no class yet: `on_*`, `er_foo_attr`);
5. an attribute that the operation lacks (`unexpectedKeyword`: `wr_attr_*`, `er_attr_operand`), or
   a `value` that is no MLIR attribute, such as `3` (`typeMismatch`: `cn_int`,
   `er_const_value_count`);
6. the number of operands, or the missing attribute `value` (`arityMismatch`: `wr_count*`,
   `er_count_type`, `cn_noattr`);
7. a `value` of another type, such as `3:i32` (`typeMismatch`: `cn_i32`, `er_const_i32_*`), or
   the first operand that is no index, an `Int` and a literal included (`typeMismatch`: `wr_*`);
8. a `_type` that is not `index` (`typeMismatch`: `rt_*`, `wr_result_*`).

Messages with **no class**, which any rejection matches: a text that is no attribute or type
(`cn_over`, `at_bad`, `ty_bad`), an unknown operation, an attribute with no name
(`wr_attr_positional`), a parameter as `value` (`cn_param`) and a text that is no operation (`fs_*`).

## An operation as a text

``__mlir_op[`index.add %{x}, %{y}`]`` is the same operation, written as MLIR prints it
(`fs_plain`, `fs_mul_order`). `%{x}` is the name of a variable, a constant or a parameter in
brackets, and nothing else (`fs_expr`, `fs_field`). Texts are joined (`fs_two`), and
`_type=` may be left out (`fs_notype`). An operand of another type is an error of the text
(`fs_Int`).

## Outside the subset

By #2505, values of other types, such as `i1` and `i32`, belong to no program of the subset.
These probes run in the compiler, and the model should say that they are outside: `ca_s_i*`
(casts to and from integers of a fixed width), `cm_2`, `cm_6`, `cm_7` and `cm_all`
(`index.cmp` and `index.bool.constant`, whose result only `Bool(…)` takes), `cm_const_i1`, `cm_true` and
`ty_i32ok`.

## Probes

`is_` basics, `op_` operations, `on_` names of operations, `wr_` wrong operands and
attributes, `rt_` `_type`, `cn_` `index.constant`, `at_` attributes, `ty_` types, `fs_`
texts, `mv_` `mlir_value`, `cv_` conversions, `du_` `__mlir_index__`, `ow_` that method in a
struct, `vl_` variables, `fd_` fields, `gn_` generics, `it_` loops, `us_` uses in other
features, `ct_` compile time, `bi_` functions the compiler evaluates, `er_` order of
errors, `cm_` comparisons, `ca_` casts, `mo_` modules.

## Status

Steps 1 to 3 of the loop are done. The model has no part of the rule yet, beyond
`__mlir_index__()` and `Int(mlir_value=…)`. [behind.json](behind.json) lists the probes on
which it disagrees.
