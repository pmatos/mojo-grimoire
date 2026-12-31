# Feature: making vectors, and what a vector lacks

A part of the feature *SIMD vectors* (#1813) of the rule loop
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)): the
constructions that [simd](../simd/README.md) (point 2) leaves open, vectors as
constants, and the error for each thing that a number or a vector lacks.

## Rule

This rule explains the recorded result of every probe in this folder. The
hypothesis was "`SIMD[t]` is `Scalar[t]`". The probes refuted it: the number of
lanes is that of the argument.

1. **`SIMD[t](x)` converts the lanes of `x`.** A vector of any length gives one of
   the same length (`s_sl1`, `s_sl17`, `al_15`), and a number one lane, so
   `SIMD[DType.uint8](300)` is `44` (`al_1`, `al_16`). A literal of a fraction is a
   `Float64` first, so `SIMD[DType.int8](1.5)` is `1` (`al_4`, `li_4`, `li_6`), though
   `Int8(1.5)` and `SIMD[DType.int8, 1](1.5)` are `violatedConstraint` (`li_1`, `li_2`,
   `li_3`). A struct converts by its `__int__` or `__float__` (`al_8`, `al_9`).
   - A `Bool` for `DType.bool`, and one in a variable for a fraction, is
     `violatedConstraint` (`s_sl6`, `al_14`).
   - No argument, two, one with a name, a list, a text in a variable, `None` and a
     `SIMDLength` are `noMatchingInit` (`s_sl4`, `s_sl7` to `s_sl9`, `al_7`,
     `al_11` to `al_13`, `al_28`).
   - `Scalar[t](v)` and `SIMD[t, 1](v)` take one number: a vector of several lanes is
     `violatedConstraint` (`s_sl2`, `s_sl3`).
2. **As a type, `SIMD[t]` lacks a parameter**, which is `arityMismatch` in a variable,
   a parameter, a result, a list and before a member (`s_sl5`, `s_sl10` to
   `s_sl13`, `al_18`, `al_20`, `al_37`). `SIMD[t, _]` and `SIMD` alone take it from
   the value (`s_sl14`, `al_19`). `SIMD[length=2](1, 2)` takes the type of the lanes from
   its arguments (`s_sl16`, `al_21` to `al_23`), but `SIMD(1, 2)` and `SIMD(x)` are
   `noMatchingInit` (`al_24`, `al_25`), while `Scalar(x)` is `x`, a number, a literal or
   a `Bool` (`al_26`, `al_27`, `sc_1`, `sc_2`, `sc_7`, `sc_8`). `Scalar()` and `Scalar` of a
   vector are `noMatchingInit` (`sc_3`, `sc_5`), and of a text `ambiguousCall` (`sc_4`).
3. **`{a, b}` where the type `T` is expected is `T(a, b)`**, for a number, a `Bool`, a
   `String` and a vector: `{}` is a zero (`br_3`, `br_4`, `br_11`), `{x}` converts `x`
   (`br_7`, `br_10`, `bx_1`, `bx_4`), and an error is that of the call (`br_6`, `bx_2`,
   `bx_3`, `bx_5`, `bx_8`, `bx_12`, `bx_13`, `bx_19`). Beside a vector its type is
   expected (`bx_14` to `bx_16`), as in a list, an argument, a default and a result
   (`bx_17`, `bx_9`, `br_13`, `dv_3`). `{fill=True}` is `T(fill=True)` (`br_9`, `bx_10`).
4. **A vector is a constant** like any other: a default value, a `comptime` one, and
   the value of a literal of either (`dv_*`). Too many values in a list are an error
   only of a call that needs the default (`dv_6`).
5. **What is missing.**
   - `for` and a comprehension over a number or a vector are `missingMethod`;
     `iter`, `enumerate` and `List` of one are `noMatchingInit` (`it_*`).
   - A subscript takes one `Int`: a slice, read or written, and a text are
     `typeMismatch`, two are `arityMismatch`, and a fraction is `violatedConstraint`
     (`ix_*`, `sb_3` to `sb_7`). A `Bool` and `None` have no subscript, `notAList` (`sb_1`,
     `sb_2`).
   - `@` and `@=` are `missingMethod` for every type (`mm_*`).
   - `DType` has no `invalid`, `uint1`, `uint2` or `uint4` (`unknownAttribute`:
     `inv_*`, `al_29`, `al_30`). It has `float8_e3m4`, `float6_e2m3fn` and
     `float6_e3m2fn`, whose values the compiler cannot print (`al_31`, `al_32`).
6. **`[a, b]` where a number or a vector is expected** has a value for each lane, and a
   number is one lane (`ln_n1` to `ln_n16`). Whether it fits is asked twice.
   - While types are found it fits when each value converts to the type of the lanes,
     whatever their number, and any literal of a number converts, a fraction to an
     integer too. So `f([1, 2, 3])` with `f(v: SIMD[DType.float64, 2])` and `f(v: String)`
     chooses the first, `[1.0, 2.0]` for a vector and an `Array` or for two types of
     vectors is `ambiguousCall`, and `["a", "b"]` fits none (`lo_h1` to `lo_h14`).
   - Where the call is instantiated, a wrong number of values is `noMatchingInit` and a
     fraction for integers `violatedConstraint`, after every type error. A function that
     nothing calls has neither (`lo_h8` to `lo_h10`).
   - A plain literal is chosen in the same way: `f(2.5)` fits `SIMD[DType.int32, 2]`
     (`ln_w6` to `ln_w11`). `True` fits a vector of bools: one lane is right, and more are
     `violatedConstraint` (`ln_w1` to `ln_w4`).
   - `any` and `all` take a vector of bools with one lane too, but no `Bool` (`ln_x*`).
7. **Braces beside an operator** wait for the choice among the declarations of its
   method: `v * {4}` is `ambiguousCall` when both `__mul__(self, o: Int)` and
   `__mul__(self, o: Self)` can take it (`lo_b4` to `lo_b6`). An augmented operator on a
   place that cannot change is `immutablePlace` before its right side is looked at
   (`lo_b1` to `lo_b3`).
8. **What a function with parameters learns** from a literal for `SIMD[D, N]`, also inside
   braces and through a default value (`lo_a1`, `lo_a3`, `lo_a4`, `ln_w12`): a literal is an
   `Int` or a `Float64` of one lane, and a list tells `D` when `N` is known.

## The programs left out

With more values than lanes, `SIMD[DType.int32, 2](1, 2, 3)` and `Int32(1, 2)`, and the
same in braces, the values past the end are dropped (`several_values_*` of
`tests/sweep/number-generic/`). With fewer, the lanes without one hold what the memory
held, or the program crashes. Such a construction is outside the subset and not recorded.

## The model

`SIMD[t](…)` is a hidden call that names `t` (`MojoGrimoire.Core.anyLengthOf?`), and
the type of its argument gives the rest. The folder's own `behind.json` lists the
programs that the model does not have: `None[0:1]`, the three small float types, and
braces for an argument whose type leaves a parameter open.
