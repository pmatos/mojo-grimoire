# What the main theorems cover

The six main theorems, `soundScalarMain`, `soundScalarFunctions`,
`soundListFunctions`, `soundListFunctionsV2`, `soundStructFunctions` and
`soundStructFunctionsV1`, are in `Soundness/SourcePrograms.lean`. Each says
of its fragment `F`:

```lean
SoundOnSource fun prog =>
  F prog ∧ SourceShape prog ∧ Ended.program (elabProgram prog) = true
```

An accepted source program of the fragment that meets the two conditions
has a permitted outcome at every amount of fuel. Without the conditions the
theorems were false: the checker accepts programs that are built from the
model's own names, and some of them get stuck. No program written as Mojo
text is known to do that. The human approved the conditions on 2026-12-25,
and #2327 pinned them.

## The conditions

`SourceShape` asks, beside the grammar of the fragment:

- A call names a function of the program, one of its structs, or the
  library's `len` or `print`. The name is not one that the library takes
  first (`String`, `range`, `iter`, `next`, `Error`) nor one that only the
  model has. The model gives such names to keyword arguments in another
  order than the parameters and to the head of a `try`, so programs with
  those are left out.
- No operand is converted to a number type, as in `Int8(x)` or `Int(True)`.
- The program is one file without generic functions, and no parameter has
  the model's name `$frame`.
- Structs are plain (`PlainStructs`): one initializer, no copy or move
  initializer, no name or field of a library type, and fields whose struct
  types the program declares. A struct that is built is not named `len`, not
  passed in registers and not printable.
- No function names the type of its errors, no parameter or struct names an
  origin, no field holds a pointer, and nothing is `@unavailable`.

`Ended.program` is a check of the program with the ends of values that
elaboration adds: each end meets a value, and no read follows an end.

## The proof

The proof has two parts. `F.written` says that the program is sound as it is
written, without the added ends (`runOpWritten`). `allowed_elaborated` says
that the ends change nothing in a program that passes `Ended.program`, so
`F.elaborated` follows, at every fuel and stack depth. The main theorems are
its instances at the default depth.

That every accepted program of the fragments passes `Ended.program` is not
proved. The human ruled on 2026-12-25 that the theorems may assume it, with
that proof as a later step. Its definition is listed as unpinned, so
`MojoGrimoireProofsTest/Soundness/Covered.lean` checks that each theorem
covers example programs, and that the examples of what the conditions leave
out are left out for the reason given here. `scripts/fragment_counts.lean`
counts the covered programs of the conformance suite.

Rejected: proving the theorems without the conditions, which needs either a
checker that refuses the model's own names or proofs about every feature
that uses them. Later proofs can drop a condition; the statement then
changes as any pinned statement does.
