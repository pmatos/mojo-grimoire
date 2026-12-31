# Current decisions: semantics, inline MLIR on indices

This page says what holds today for `__mlir_type.index` and the operations of MLIR's `index` dialect
(#2505). The rule itself, with its probes, is
[tests/sweep/inline-mlir/README.md](../../tests/sweep/inline-mlir/README.md).

## How the model holds it

No constructor of the core syntax is new. An index is a value of the library's struct `_MlirIndex`, which
holds an `Int` (`Parse/IndexerSource.lean`), and an operation is a function of numbers on two `Int`s.

| Step | Module |
| ---- | ------ |
| The tokens of each form become a call of a name that no program can write | `Parse/InlineMlir.lean`, `Core/MlirNames.lean` |
| The texts between backticks | `Parse/InlineMlirText.lean` |
| Constants, the attribute `value`, and what an operation is where a constant must stand | `Comptime/MlirConstants.lean` |
| Whether the attribute `value` is a constant where nothing is computed | `Comptime/ReducedConstants.lean` |
| Functions with `@always_inline("builtin")` on known arguments | `Comptime/KnownIndices.lean` |
| Types, the order of the errors, and the function of numbers that the call becomes | `Parse/MlirCalls.lean`, `Check/MlirErrors.lean` |
| Which operations on constants are constants | `Core/FoldedIndices.lean` |
| The results | `Core/IndexDialect.lean` |

- **Two more structs.** `_MlirHeld` is the type of the variable of a loop over indices, which
  converts to nothing. `_MlirOther` is every other type of MLIR: the model only knows that it is no index.
- **Equal indices.** The normal form of an index is that of its number, so `P[f(n)]` and `P[n + n]` are one
  type when the function `f` with `@always_inline("builtin")` adds `n` to itself.
- **When it is computed matters.** `IndexPhase` says whether an operation is computed as the program runs,
  where it is written, by a function at compile time, or in the place of a call that is known. The four differ
  in the divisions ([the table](../../tests/sweep/mlir-edges/README.md#divisions)): two of them have no result where
  indices of 32 bits would give another one.
- **Written numbers.** `writtenNumber?` in `Core/FoldedIndices.lean` says which numbers are constants where they are
  written. The subscript of an array uses it too (`checkConstantIndex`), with inline MLIR or not.
- **The attribute `value`.** It is a constant only when its normal form is a number, with the bodies of the evaluated functions
  in place (`reducedNumber?`). The pass that checks the declarations decides it, so a parameter, or a call that runs, is an error
  there for all values.
- **Other names of `Int`.** `SIMD[DType.int, 1](mlir_value=i)` is a call with a keyword until the type is known
  (`namedIndexValue?`), so a function of the program may have a parameter `mlir_value`.
- **A run without a result.** A division by zero, or a shift by more than 63, has no defined result as the
  program runs. The model ends such a run outside the subset, as it does for a shift of an `Int` (ruled 2026-12-30). At compile time a division by zero is
  `failedEvaluation`.

## Outside the subset

`index.cmp`, `index.bool.constant`, the casts, `i1`, every integer of a fixed width and
every other dialect are outside: #2505 excludes them. The comparisons need a type `i1` that only `Bool` takes.

## What is behind

These probes disagree, and `behind.json` of their folder lists each with #2501:

- `ca_*`, `cm_*` and `fs_cmp` use what is outside the subset.
- `dc_int_mlirvalue` and `mi_field` read `Int._mlir_value`, whose type is of another dialect.
- `ty_paramsub`: brackets after `__mlir_type.index` have the error of a struct without parameters.
- `ty_result_ref`: a result `ref T` without an origin is a syntax error for every `T`.
- `us_enumlen`: a call of `len` whose result is no `Int` fails late where it is printed, for every struct.
- `na_shadow_type`: a variable named `__mlir_type` does not hide the word in the type of another variable.
- `wi_u8` and `wi_u8and`: `ys[UInt8(7)]` past the end of an array is rejected, and `ys[Int(UInt8(7))]` fails as
  it runs. The model has one expression for both.

## Likely bugs of the compiler

Five, each with a draft in `docs/conformance/compiler-bugs/issue-2505-*.json`. The human ruled four of them on
2026-12-30: `ceildivs` of the smallest index and the divisions that stop give the exact result, the unsigned divisions of a
known call are unsigned, and an array takes a folded subscript. The model departs in a PR of its own, once
their entries are in the decision log. `ceildivs` by a negative number at compile time is not ruled yet. Until then the model does
what the compiler does.
