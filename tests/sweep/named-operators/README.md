# Feature: operators, constructors and copies called by name

Part of the features of #1284, #1331 and #1459
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): what
`x.__add__(y)`, `Int.__add__(x, y)`, `p.__init__(a)` and `P.copy(p)` do.

## Rule

`x` is an `Int`, a sized number or a float; `nb_OPERATION_TYPE_OPERAND` names a probe,
with `I` for `Int`, `U` for `UInt8`, `F` for `Float64` and `B` for `Bool`.

1. **`x.__op__(y)` is `x op y`**, `y.__rop__(x)` is `x op y` too, and `x.__iop__(y)` is
   `x op= y` (`nb_add_`, `nb_radd_`, `nb_iadd_`). `__ipow__` takes an `Int` only:
   another number is `typeMismatch`, and a literal of a fraction `violatedConstraint`
   (`nb_ipow_`, `nt_9`).
2. **The comparisons also have short names**, `x.eq(y)` and so on, but not those of a
   `Bool`, which has `&`, `|`, `^` and the comparisons only.
3. **An operand of another type is rejected as the argument of any call is**
   (`typeMismatch`), and is not converted as an operand of `op` may be (`nb_add_I_bad`).
4. **`__bool__`, `__int__`, `__float__`, `__abs__`, `__round__` and `__divmod__` are the
   functions** `Bool`, `Int`, `Float64`, `abs`, `round` and `divmod`. A literal has its
   own type, with `__int__` and `__bool__`, `__float__` if it has a fraction, and the
   operators: `(3).__int__()` is an `Int`. It has none of the others
   (`unknownAttribute`, `di_*`).
5. **`T.method(x, …)` is `x.method(…)`** for a built-in type `T`, and `T.copy(x)` a copy
   of `x` (`nb_T_`, `nb_copy_`). Both operands are of the type `T`, or a literal: any other
   value is `typeMismatch` (`nt_1` to `nt_6`, `nt_8`), but a member that `T` lacks is
   `unknownAttribute` first (`nt_7`). A variable named `Int` hides the type (`nb_hidden`).
6. **`p.__init__(a)` is `P(a)`**, a new value. `p` stays as it is and is not even used, so
   it may be uninitialized (`nb_init_`). `P.__init__(a)` is the same.
7. **A receiver that is a call runs before the operand**, in a reflected call too
   (`nb_call`, `nb_callself`).

## Probes

`operators.template` has a struct of one `Int` and a function that prints when it is
called. The first four lines of most probes make the operands.

## Status

`literal_hash` calls `__hash__` of numbers: a literal has none (`hl_`).

The model agrees with all 305 probes.
