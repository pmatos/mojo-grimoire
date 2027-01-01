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

A second agent then tried to break the rule. Its probes are in [mlir-edges](../mlir-edges/README.md),
a folder of its own for the size limit. A name with `*` below may match probes of both.
They added rules 11 and 12 and corrected most others. A review then corrected 4, 8, 11, 12 and the divisions.

## Rule

1. **The type.** `__mlir_type.index` is a type like any other: of a variable, a field, a
   parameter, a result, an argument in brackets, an error, a constant of a type (`fd_*`,
   `vl_*`, `ct_param`, `ty_raises`, `us_static`). A name may stand for it
   (`ty_aliaslocal`, `ct_alias`, `mo_alias`). `` __mlir_type.`index` `` and
   ``__mlir_type[`in`, `dex`]`` are the same type (`ty_tick`, `ty_brk*`). A space or a
   comment may follow `index` (`ty_tailspace`, `tx_typecomment`), but nothing else, and no
   space stands before it (`tx_typetrail`, `ty_lower`, `ty_headspace`). `__mlir_type`,
   `__mlir_op` and `__mlir_attr` are names that a program may give to something else, which
   then hides them in the block of its declaration, and in the lines under a `for`, a `with` or an `except`
   (`na_*`, `sc_*`). A field, a method and the name of an argument hide nothing (`nm_*`),
   but a member of an extension does inside that extension (`sc_ext_method`).
2. **Its values** are copied and moved as a number is: `x^` leaves `x` usable
   (`vl_transfer_use`), and a use before the first store is an error (`vl_uninit2`). It has
   no members, no operators and no initializer: `x.foo` and `x.copy()` are
   `unknownAttribute`, `x + x`, `x == x`, `x()` and `if x` `missingMethod`, `x[0]`
   `notAList`, `__mlir_type.index()` `noMatchingInit` (`us_op_*`, `us_ifidx`, `vl_dotcopy`,
   `us_noinit_ctor`, `vo_*`).
3. **As a type argument** it is `AnyType`, `Copyable`, `ImplicitlyCopyable`, `Movable`,
   `Deinitable`, `RegisterPassable` and `TrivialRegisterPassable` (`bd_*`), and nothing else: no `Writable`, `Equatable`, `Hashable`,
   `Defaultable`, `Boolable` (`gn_*`, `us_print`, `us_eqgen`, `us_defaultinit`,
   `ty_dict_key`). There `x.copy()` works (`gn_copyable`). `conforms_to` of the type itself
   is `False` for every trait, `AnyType` included (`us_conforms`, `bd_conf`), and tells the
   truth of a type parameter that stands for it (`gn_comptime_eq`, `bd_confT`). A struct with such a field derives what the field
   allows (`fd_wise`, `fd_regpass`, `fd_eq`, `fd_writable`, `fd_hash`).
4. **Conversions.** There is none, in either direction (`cv_*`, `ct_param_lit`,
   `us_pass_Int_param`, `us_dunder_getter_int`). Only `n.__mlir_index__()` gives an index
   and `Int(mlir_value=x)` an `Int`, both keeping the 64 bits (`us_roundtrip`).
   `__mlir_index__` is a method of every integer of one lane and of an integer literal;
   of a float it is `violatedConstraint`, and so of two lanes. When a vector of `Int`s is a constant (a name
   of one, one written number for every lane, or a sum of these), it is `typeMismatch` instead (`du_simd`,
   `vi_*`). The index of a constant vector may be dropped. `Bool` and a text have none (`du_*`). A struct may declare it, with any result unless it is an
   `Indexer` (`ow_*`). Only `Int` takes `mlir_value`, alone, by
   name, and only an index (`mv_*`, `vk_*`, `lt_*`). **What a name means decides**, not its spelling: `SIMD[DType.int, 1]`, a constant
   for `Int` and `Same[Int]`, a constant with parameters, are `Int` (`wp_*`). A type, a function or a variable of the program
   named `Int8`, `Bool` or `Optional`, and a member `x.Int`, take `mlir_value` as any other name (`mn_*`, `mm_*`). A literal of an integer wraps to 64 bits
   (`mi_litbig`, `du_lit*`, `du_ctlit`).
5. **Constants.** `` __mlir_attr.`N:index` `` is a value of the type (`is_attr`), at compile
   time too (`ct_global_ann`). `N` is decimal or `0x…`, with a `-` before it; spaces are
   free, and leading zeros mean nothing (`at_lead0`, `cn_hex`, `at_negsp`). It must fit 64
   signed bits, also in base 16, and `-0` is an error (`cn_over*`, `cn_minover`,
   `at_hexmax`, `at_neg0`, `tx_*hex*`). What follows a whole attribute is ignored (`at_trail`,
   `at_comment`, `tx_comma`): so `1_000:index` is `1`, with no type, which is an `i64`, no index
   (`at_under`, `at_expr`, `at_exp`, `at_bin`, `at_hexcase`, `tx_hexbad`). The word `index` ends where a
   letter, a digit, `_`, `$` or `.` does not go on: `3:index32` is an error (`tx_index32`,
   `tx_indexdot`). `__mlir_attr[…]` **joins texts**, and a constant of the type stands there as
   the text `N : index`. So `[k]` is `k`, ``[`-`, k]`` is `-k`, ``[`3`, k]`` puts a `3` before
   its digits, and `` [k, `:i32`] `` is still the index `k` (`tx_bracket*`, `at_brk*`). A
   parameter in brackets and a call that is known while building may stand there
   (`cn_p_attrb`, `at_brksum`, `at_brkcall`), but nothing can be put before a parameter
   (`at_brkparamneg`). A variable or an operation there is `valueAsType` (`at_brkdyn`, `at_brkop`).
6. **Operations.** `` __mlir_op.`index.OP`(a, b) `` for the names in the table below. It is an
   expression, and as a statement its value is dropped (`us_statement`). With no call it is a
   value of a type of its own, `__mlir_type.none`, also when no such operation exists. It
   converts to nothing, `None` included, and has no members (`on_bare`, `on_index`, `cn_nocall`,
   `ob_*`), so an operation has no other name (`on_var`, `on_alias`).
7. **Operands** are read from left to right, each where it stands: a variable, a field, an
   element or a getter's result is read before the next operand runs (`us_order_late`,
   `us_field_late`, `us_listidx_late`, `us_order_getter_late`, `or_*`), unlike an argument of a
   function (`us_call_late`, `or_nestcall`). What an operand uses last dies before the next one
   runs (`us_dtor`, `us_dtor_temp`, `us_dtor_last`, `us_raise_mid`).
8. **Attributes** stand in brackets, by name. `value=` of `index.constant` must be a number **where nothing is
   computed**: its normal form is, the one that tells whether two types are the same (`va_*`, `hv_*`, `cn_p_*`).
   - Known there are literals, `+`, `-`, `*`, shifts and operators on bits, comparisons and a choice by one, conversions
     of literals, and calls of functions, methods and initializers with `@always_inline("builtin")` (`vs_*`).
   - Unknown are a parameter in brackets, the variable of a `comptime for`, a call of any other function (`abs` and
     `Bool(…)` too), `//`, `%` and `**` of two `Int`s, a conversion of an `Int` to another type, `Int.MAX`
     and an element of a list. What is unknown may cancel out: `n * 0`, `f() - f()`.
   - A constant with a name is what it was declared with, so `comptime k = f()` is unknown too. This holds in
     a function never called (`va_unused`). A variable is an error (`cn_var`). `_type=__mlir_type.index` may be added to any operation (`rt_index`,
   `cn_type`, `wr_type_alias`), and `Tuple[__mlir_type.index]` there means the same (`dc_tuple1_*`).
   `_properties=` gives the same constant, wins over `value=`, and
   ignores other entries (`cn_props`, `tx_props*`); on `add` it is an error (`tx_opprops`).
9. **At compile time** an operation is no constant where it stands (`valueAsType`:
   `ct_direct_op`, `ct_param_op`, `ct_default_op`, `pa_*`), whatever its operands are, since they are
   never looked at (`ep_ct_*`, `xb_*`). A function that holds one may run there (`ct_fn_*`,
   `ct_call`, `ct_param_call`). `index.sizeof` fails there (`ct_fn_sizeof`).
10. **Loops.** The variable of a `for` over a list, an array, a `Span`, an `Optional`, the
    values or items of a dictionary, `zip` or `enumerate`, and what `next` gives, has a type
    that wraps the index. It converts to nothing, and nothing converts to it (`typeMismatch`:
    `it_*`, `lo_*`), as for a list of functions. A list made of such variables, `[x]` or
    `[x for x in xs]`, holds the wrapped type too (`lo_list`, `lo_compwrap`). A `comptime for`, a
    slice, a `Deque` and a `LinkedList` do the same (`pa_forlist`, `lo_slice`, `lo_deque`,
    `lo_linked`). It fits `TrivialRegisterPassable` and `ImplicitlyCopyable`, as the index does (`ow_trp`, `lo_genwrap`).
    `rebind[__mlir_type.index](x)` gives the index, to read only (`it_rebind`, `lo_rebindref`).
    The parts of a tuple in a list are indices (`lo_unpack`, `ow_wrapsize`). An element by its number, `pop`, `reversed`, `*args` and an iterator of
    the program, in `enumerate` too, give the index itself (`it_range`, `it_pop`, `it_reversed`,
    `it_variadic`, `us_iter`, `ow_enumown`).
11. **Functions with `@always_inline("builtin")`** may hold constants (`bi_*`) and the operations
    `add`, `sub`, `mul`, `divs`, `divu`, `rems`, `remu`, `floordivs`, `ceildivs`, `ceildivu`,
    `and`, `or`, `xor`, `shl`, `shrs` and `constant`. The others are `invalidDecorator`, also in a function
    never called (`bo_max*`, `bo_min*`, `bo_shru`, `bt_sizeof`), except on constants written there
    (`cf_max_builtin_const`). A call on arguments known while building is a constant everywhere: as
    `value=`, as a default, and in a type, where `f(3)` and `6` are the same (`bo_*`, `bt_eq*`,
    `bo_sym_*`). Such a call differs from one at run time or in a function that runs at compile time:
    - `divu`, `remu` and `ceildivu` **divide as signed numbers**, a likely bug, and some divisions of numbers past
      32 bits have no result ([the table](../mlir-edges/README.md#divisions));
    - a division by zero, and `shrs` past the width, fail when the result is used
      (`bo_divzero`, `bo_divzero_unused`, `bs_shrspos`); `shl` past the width gives 0 (`bs_shl`).

    Which arguments are known in a function that runs is [its own rule](../mlir-edges/README.md#known-arguments) (`kc_*`).
12. **Folding.** An operation on constants written there is itself a constant in two places (`fold_*`,
    `fa_*`). `^` after it is `transferFromConstant`, as after `Int(3) + Int(4)`. In the subscript of
    an array it counts as known, and is then `valueAsType` by rule 9.
    - Its operands are constants in `__mlir_attr`, such operations, or `n.__mlir_index__()` and
      `Int(mlir_value=i)` of constants, with the operators of numbers but `//`, `%` and `**` (`fw_s_*`, `fw_t_*`).
      `mul` of anything by `` `0:index` `` on the right is one too.
    - **Only if indices of 32 bits would give the same lowest 32 bits** (`fw_*`): `add`, `sub`, `mul`,
      `and`, `or` and `xor` always do; a quotient, a remainder, a `max` and a `min` do for small operands;
      a shift by 32 or more never counts. So `divs(2 ** 40 + 3, 7)` is no constant, and `divu(-9, 7)` neither.
      What is no constant is computed as any other operation there (`dw_fnc_*`, `dw_bic_*`).
    - A constant with a name does not fold (`fold_ctk`, `fa_ctk`), nor do `sizeof`, a division by zero,
      or an operation written as a text (`fold_sizeof`, `fold_div0`, `fold_text`). A call of a plain function
      on it is none (`fold_I`, `fa_call`).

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
the levels differ. The model ends such a run outside the subset (ruled 2026-12-30). At compile time these have a meaning: a division by zero is
`failedEvaluation` (`ct_div_zero`, `ct_ceilu_zero`, `ct_remu_zero`), the smallest index by -1
wraps (`ct_div_overflow`), and a shift past the width gives 0, or -1 for `shrs` of a negative
number (`ct_shift_past`).

**Five likely bugs of the compiler** are in these results, four of them ruled ([list](../mlir-edges/README.md#likely-bugs-of-the-compiler)).

## Errors

They come with the errors of types, also in a function never called and in a branch of
`comptime if` that is not taken (`er_unusedfn`, `er_dead`, `eo_ctif*`), in the order of the statements
(`er_stmt_*`, `er_fnorder*`), before any error of paths (`er_flow`, `er_uninit`, `eo_moved_type`).
What the target of an assignment or its type has comes first (`eo_target_*`, `eo_ann_unk`, `eo_immut`).
For one operation, in this order:

1. an attribute given twice, before any of them is read (`unexpectedKeyword`: `ep_dup_*`,
   `wr_type_twice`, `cn_dup`);
2. the attributes from the left: one with no name, or an error inside one
   (`er_attr_unknown`, `er_attr_bad_operand`, `er_attr_var_operand`, `er_type_operand`,
   `ep_named_unnamed`, `ep_unnamed_dup`);
3. where only a constant may stand, the operation itself (`valueAsType`: `ep_ct_*`, `xb_*`);
4. the operands from the left, each with the first error of these: it is given by name or with
   `*` (`unexpectedKeyword`: `wr_keyword`, `wr_star`, `er_keyword_unknown`), it holds an error, a call
   that raises where nothing catches it included (`raisingCall`: `eo_raise_*`, `eo_type_raise`;
   `er_type_unknown`, `er_opunk_operand`, `er_inner_first`), it is a variable that cannot be
   copied (`implicitCopy`: `wr_noncopy*`, `er_generic`, `eo_noncopy_*`), or it is no value in a register,
   such as a `String`, a list, a struct that is not `RegisterPassable`, or a type (`typeMismatch`:
   `wr_mem_*`, `wr_attr_mem`, `er_keyword_mem`);
5. a `_type` that is no type (`valueAsType`: `wr_type_notype`, `er_type_value_operand`);
6. an operation that does not exist (no class yet: `on_*`, `er_foo_attr`);
7. with no `_type`, a `value` that cannot be used: a parameter (no class: `cn_param`,
   `eo_const_param_*`), or no MLIR attribute, such as `3` (`typeMismatch`: `cn_int`, `ep_int_foo`,
   `er_const_value_count`). **With `_type`** such a `value` counts as missing in step 9
   (`arityMismatch`: `cn_p_type`, `eo_const_int_type`, `eo_const_param_type`);
8. an attribute that the operation lacks (`unexpectedKeyword`: `wr_attr_*`, `er_attr_operand`,
   `ep_int_foo_type`);
9. the number of operands, or the missing attribute `value` (`arityMismatch`: `wr_count*`,
   `er_count_type`, `cn_noattr`);
10. a `value` of another type, such as `3:i32` (`typeMismatch`: `cn_i32`, `er_const_i32_*`), or
    the first operand that is no index, an `Int` and a literal included (`typeMismatch`: `wr_*`);
11. a `_type` that is not `index` (`typeMismatch`: `rt_*`, `wr_result_*`).

`invalidDecorator` of rule 11 follows the errors of types of its function and precedes those of the
next (`bs_order_err`, `bs_then_type`).

Messages with **no class**, which any rejection matches: a text that is no attribute or type
(`cn_over`, `at_bad`, `ty_bad`), an unknown operation, an attribute with no name
(`wr_attr_positional`), a parameter as `value` (`cn_param`), a text that is no operation (`fs_*`), and
a function that fails while the program is built with no reason in the error (`bo_divzero`, `tk_*`).

## An operation as a text

``__mlir_op[`index.add %{x}, %{y}`]`` is the same operation, written as MLIR prints it
(`fs_plain`, `fs_mul_order`), or in MLIR's general form (`tx_textgeneric`). `%{x}` holds a name, with
no space (`fs_expr`, `fs_field`, `tx_textspace`), or `%{type_of(x)}` stands for the type of a variable
(`dc_typeof*`). The name of a variable or an
argument is an operand. The name of a **constant or a parameter in brackets is replaced by its value as a
text**, so it fits `index.constant %{k}` (`fs_constv`, `fs_param`) and is an error as an operand
(`tk_*_typed`, `tk_param`), as an `Int` always is (`fs_constp`, `tk_int_k`). Texts are joined (`fs_two`,
`xb_text_nl`), and `_type=`, the only keyword, may be left out (`fs_notype`, `xb_textkw`). With a constant in the text and
no `_type`, the result has the type `None` (`tk_const_k`, `tk_kk`, `tk_k_var`). The names are checked from the
left as operands are, then `_type`, then the text (`xb_text_*`). An operand of another
type is an error of the text (`fs_Int`).

## Outside the subset

By #2505, values of other types, such as `i1` and `i32`, belong to no program of the subset. The model should say
that these are outside: `ca_s_i*`
(casts to and from integers of a fixed width), `cm_2`, `cm_6`, `cm_7` and `cm_all`
(`index.cmp` and `index.bool.constant`, whose result only `Bool(…)` takes), `cm_const_i1`, `cm_true` and
`ty_i32ok`.

## Probes

`is_` basics, `op_` operations, `on_` names of operations, `wr_` wrong operands and
attributes, `rt_` `_type`, `cn_` `index.constant`, `at_` attributes, `ty_` types, `fs_`
texts, `mv_` `mlir_value`, `cv_` conversions, `du_` `__mlir_index__`, `ow_` that method in a
struct, `va_`, `vs_` the attribute `value`, `vk_`, `wp_`, `lt_`, `mn_`, `mm_` names that take `mlir_value`, `kc_` known arguments, `dw_`
divisions by when they are computed, `vl_` variables, `fd_` fields, `gn_` generics, `it_` loops, `us_` uses in other
features, `ct_` compile time, `bi_` functions the compiler evaluates, `er_` order of
errors, `cm_` comparisons, `ca_` casts, `mo_` modules. Those of mlir-edges are listed in
[its README](../mlir-edges/README.md).

## Status

The model follows the rule: `lean/MojoGrimoire/Parse/InlineMlir.lean` reads the forms, and
[the decision page](../../../docs/decisions/semantics-inline-mlir.md) says where the rest is.
[behind.json](behind.json) and [the one of mlir-edges](../mlir-edges/behind.json) list the probes on
which it still disagrees: those of the section above, and those the decision page names.
