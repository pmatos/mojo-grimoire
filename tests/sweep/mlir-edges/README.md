# Feature: inline MLIR on index values, its edges

More probes of [inline-mlir](../inline-mlir/README.md) (#2505), which states the one rule for
both folders. They were written by a second agent, each to give another result than some
other rule that fits the first probes would. They have a folder of their own because a list of
probes behind has a size limit. They use the template of `inline-mlir`.

| Probes | About |
| ------ | ----- |
| `hv_` | what may stand as `value=` of `index.constant` |
| `bo_`, `bt_`, `bs_`, `cu_`, `cf_` | operations in functions with `@always_inline("builtin")`, and on constants |
| `fold_`, `fa_` | operations on constants before `^` and in subscripts |
| `or_` | when an operand is read, and when what it uses dies |
| `eo_`, `ep_`, `xb_` | two errors in one operation |
| `na_`, `ob_` | the names `__mlir_*` as names of the program, and operations with no call |
| `tx_`, `at_`, `ty_`, `tk_` | texts of attributes, types and operations |
| `lo_`, `ow_` | variables of loops over indices |
| `pa_` | parameters in brackets and constants |
| `vo_`, `li_`, `li2_`, `di_`, `bd_` | operators, collections and bounds of traits |
| `mi_`, `du_`, `mv_` | `__mlir_index__()` and `mlir_value` |
| `us_` | uses in other features |
| `dc_` | what the [reference on inline MLIR](https://mojolang.org/docs/reference/inline-mlir/) shows |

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
- `conforms_to(__mlir_type.index, AnyType)` is `False` (3).
- `18446744073709551621.__mlir_index__()` is 5 (4).

## Status

Recorded, with no part of the model yet. [behind.json](behind.json) lists the probes on which
it disagrees.
