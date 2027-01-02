# Feature: inline MLIR on index values, its edges

More probes of [inline-mlir](../inline-mlir/README.md) (#2505), which states the one rule for
both folders. They were written by a second agent, each to give another result than some
other rule that fits the first probes would. They have a folder of their own because a list of
probes behind has a size limit. They use the template of `inline-mlir`.

| Probes | About |
| ------ | ----- |
| `hv_` | what may stand as `value=` of `index.constant` |
| `bo_`, `bt_`, `bs_`, `cu_`, `cf_` | operations in functions with `@always_inline("builtin")`, and on constants |
| `fold_`, `fa_`, `fw_` | operations on constants before `^` and in subscripts, `fw_` by the size of the numbers |
| `kn_`, `wi_` | constant numbers before `^` and in the subscript of an array, with and without inline MLIR |
| `gp_` | generated programs that combine features, each of which the model once had wrong |
| `or_` | when an operand is read, and when what it uses dies |
| `eo_`, `ep_`, `xb_` | two errors in one operation |
| `na_`, `ob_` | the names `__mlir_*` as names of the program, and operations with no call |
| `nm_` | these names as those of fields, methods, arguments and parameters |
| `sc_`, `ol_` | the block in which a name of the program hides one of them, `ol_` with blocks on one line |
| `sn_`, `st_`, `sf_`, `tp_` | in `inline-mlir/scoped_names_*`: what is `Int` where `mlir_value` is given |
| `hn_`, `nf_`, `kg_` | which function a known call runs: one whose name is hidden, one inside another, and the gaps |
| `vi_` | `__mlir_index__()` of a vector of several lanes |
| `tx_`, `at_`, `ty_`, `tk_` | texts of attributes, types and operations |
| `lo_`, `ow_` | variables of loops over indices |
| `pa_` | parameters in brackets and constants |
| `vo_`, `li_`, `li2_`, `di_`, `bd_` | operators, collections and bounds of traits |
| `mi_`, `du_`, `mv_` | `__mlir_index__()` and `mlir_value` |
| `us_` | uses in other features |
| `dc_` | what the [reference on inline MLIR](https://mojolang.org/docs/reference/inline-mlir/) shows |

## Divisions

A division is computed in one of four ways, and they differ (`dw_*`). A result **agrees** when the same division of the
operands cut to 32 bits, with their signs, has a result with the same lowest 32 bits. So `floordivs(2147483648, 2)` agrees,
and `floordivs(2147483648, 3)` does not.

| Operation | As the program runs | In a function that runs at compile time (`dw_fn_*`, `dw_par_*`) | In a known call of a builtin function (`dw_bi_*`, `dw_run_*`) |
| --- | --- | --- | --- |
| `divs` | exact | exact | exact |
| `floordivs` | exact | exact if it agrees, else `failedEvaluation` | exact |
| `rems` | exact | exact | exact if it agrees, else an error |
| `ceildivs` | exact, but for the smallest index | 1 more than `divs` if `rems` is positive | exact if it agrees, else an error |
| `divu`, `remu`, `ceildivu` | unsigned | unsigned | as `divs`, `rems`, `ceildivs` |

- The error in a known call has no class. Two negative operands of `ceildivs` or `ceildivu` lose their signs before the 32
  bits are compared, unless the first is the smallest index: -1 by -2147483648 is an error.
- The fourth way is rule 12: constants written there. It has the results of the second column, cut to 32 bits
  without signs for a name with `u`, and `ceildivs` wraps at 32 bits too. So -2147483648 by 3 is no constant (`dw_fold_*`).
- A parameter in brackets of a plain function is an argument of the second way (`dw_par_*`). There the levels of the
  compiler disagree on `ceildivs` by a negative number: after `def q[a: Int, b: Int]()`, the constant `q[7, -2]()` is -3,
  the exact result, at `-O0`, and -2 at `-O1`, `-O2` and `-O3`. The model gives -2, and no probe records it.

## Known arguments

A call of a function with `@always_inline("builtin")` in a function that runs is known (rule 11) when each argument is (`kc_*`):

- one **in brackets** always is, whatever it is made of (`br[Int(-14) // 2]()`);
- one in parentheses is when it is written with numbers, `Int(…)` of a literal, `+`, `-`, `*`, the name of a constant
  whatever that was made of, a bound such as `Int.MIN`, `comptime(…)`, or such a call. A default value is as well;
- `//`, a conditional expression, a call of another function, `materialize` and a variable are not: the call is
  computed as the program runs;
- this holds for a static method too. A method on a value is never known.

A division without a result in such a call is no error when `_ =` drops it (`kc_zerobrun`).

The function may have parameters that are types, and so may its struct (`tp_*`). It may stand inside another function, with the names
of that one (`nf_*`).

The scope of the call decides which function it is (`hn_*`). A nested function, a variable, a parameter or a constant named as a
function of the file hides it, so `low(7)` runs the nearest `low`, known or not. The body and the default values are read where the
function stands: a nested `low` changes nothing in a function of the file that calls `low` (`hn_through`, `hn_default*`).

## The names of `Int`

`NAME(mlir_value=i)` takes an index where `NAME` means `Int`. Only the scope of the name decides it:

- The name `Int` in another place changes nothing (`sn_*`): a parameter, a variable, a field, a method, a target of a loop, a
  comprehension, an `except` or a `case`, or a word of a function type such as `def(mut Int) thin -> None`.
- A declaration in a block counts after it and in that block: before `var Int = 3`, `Int` is the type (`sn_before`, `sn_block`).
- A constant that stands for `Int` is one of its names: in the file, a block, a struct or a trait of it (`st_trait*`), and with parameters in brackets, by
  place, by name or by default (`sf_*`). A function with `@always_inline("builtin")` sees them as any other does.
- A block on the line of its `for`, `if`, `else`, `while`, `try` or `def` is a block as well: what it declares hides
  `__mlir_attr` no further (`ol_*`).

## Likely bugs of the compiler

Five ([ceildivs](../../../docs/conformance/compiler-bugs/issue-2505-ceildivs-min.json),
[the stop](../../../docs/conformance/compiler-bugs/issue-2505-division-trap.json),
[unsigned](../../../docs/conformance/compiler-bugs/issue-2505-builtin-unsigned.json),
[subscript](../../../docs/conformance/compiler-bugs/issue-2505-folded-subscript.json),
[negative divisors](../../../docs/conformance/compiler-bugs/issue-2505-ceildivs-negative.json)). The first four are ruled
(2026-12-30): the fixed result is the exact one, the unsigned one, and an accepted subscript. The model follows the compiler until
their entries are in the decision log:

- `ceildivs` of the smallest index by a positive number has the wrong sign, for
  constants and at run time (`op_ceildivs_min`), but not at compile time (`ct_ceil`), unless both
  operands are constants written in the function (`cf_ceil_*`). It
  computes `-(-a / b)`, and `-a` wraps. LLVM fixed it on 2026-12-11.
- `floordivs` of -9223372036854775807 by -1 and `ceildivs` of 9223372036854775807 by -1
  stop the program, though the results fit. The tables leave these out. At compile time
  `floordivs` is right (`ct_div_overflow`).
- `divu`, `remu` and `ceildivu` of rule 11 are signed when the arguments are known while building:
  `divu(-7, 2)` is -3 there and 9223372036854775804 at run time (`bo_divu`, `bo_remu`,
  `bo_ceildivu`, `bs_*`, `cu_*`).
- An array takes no folded operation in its subscript, and a `List` does (rule 12,
  `fa_add`, `fa_list`).
- `ceildivs` by a negative number is wrong in a function that runs at compile time: 7 by -2 gives -2
  (`dw_fn_ceildivs`, `dw_both_big`), but not for small constants written there, which rule 12 folds (`dw_both_small`).

A call of an argument that is a function, in the length of an array, [crashes the
compiler](../../../docs/conformance/compiler-bugs/issue-2505-function-argument-crash.json), so no `hn_*` probe has it. The model
rejects it, as it does for a variable.

## Predictions that failed

Each of these corrected the rule. The number is that of the rule.

- `n * 0` with a parameter `n` is accepted as `value=` (8), and a call of a plain function is not.
- `value=3` with `_type` is `arityMismatch`, not `typeMismatch` (errors, 7).
- An attribute given twice comes before an unknown name in either of them (errors, 1).
- The operands of an operation where a constant must stand are never looked at (9).
- `maxs`, `shru` and `sizeof` cannot stand in a function with `@always_inline("builtin")`, and `divu` is
  signed there (11).
- `` __mlir_op.`index.add`(a, b)^ `` is an error when `a` and `b` are constants (12), and such
  an operation is an error in the subscript of an array.
- `%{k}` of a constant is a text and no operand (texts).
- An operation with no call has no value of the type `None`: its type converts to nothing (6).
- `3:index.foo` is an error, though text after an attribute is ignored (5).
- `v.__mlir_index__()` of a vector of two lanes is `violatedConstraint`. Only a constant of `Int`s
  is `typeMismatch` (4).
- A field or a method named `__mlir_attr` or `__mlir_op` hides nothing (names).
- `conforms_to(__mlir_type.index, AnyType)` is `False` (3).
- `18446744073709551621.__mlir_index__()` is 5 (4).
- An operation on large constants is no constant, though the same on small ones is (12).
- `Int(Int8(3))^` is accepted: a number that has another type already is converted by a call. The
  index of any constant number is a constant, whatever its type.

## Status

The model follows the rule ([its status](../inline-mlir/README.md#status)).
[behind.json](behind.json) lists the probes on which it still disagrees. Those on known calls (`kg_*`) have four causes, which are gaps
of programs without MLIR too ([builtin-inline](../builtin-inline/README.md#status), `sp_*`):

- The function is overloaded (`kg_count`, `kg_type`, `kg_static`, `kg_length`, `kg_rems`), or its body names a constant from outside it
  (`kg_const_*`, `nf_const_around`). The model does not take the call as known. It runs the call instead, or finds no length in a type.
  A call that should fail while building then prints a value, and `remu` is unsigned where the compiler divides with signs.
- A known call in the subscript of an array, past its end, fails as it runs (`kg_subscript*`).
- A nested function does not see constants declared together, `comptime A, B = Int, Bool` (`kg_two_names`).
- A constant with a parameter that is a type is a `duplicate` of one around it with the same name (`kg_two_consts`).

310 programs of a generator that
combines operations with lists, dictionaries, loops, closures, generics, errors and functions at compile
time agree; the five that did not at first are the `gp_` probes.
