# The call step of the second pass

This page continues [second-pass.md](second-pass.md) with the step of
`TypeCleanup.DropBelow` for a call, the third step of part 2 of the plan on
#38. A source call `f(args)` is wrapped as `withDropsOf (f(args')) pre early
post`, with `WrapsList args args'`. The step has two halves:

- **The body**: the unwrapped check of `f(args')` against `f(args)`. It is
  proved here up to its last check, `finishCall` (`call_body`).
- **The finish and the wrapper**: `finishCall`, and the releases around the
  call. They are the next step; the questions they raise are settled below.

## What is proved

`call_body` (`Check/ElaborationDropCall`): the check of `f(args)` is
tracked by the check of `f(args')`, for any `late`, target and scalar
setting on either side, given three things:

- the call is not one of `len` with one argument and no signature, which
  has a step of its own (part 3); a program's own `len` has a signature and
  is covered;
- `FirstClass`, the premise of `typeFirst` for a subscript of a struct
  (below);
- `FinishTracks`: the tracking of `finishCall` from the states and places
  that the arguments' check gives. The premise also has the source run of
  `checkArgs` from the call's own start state: every check before it
  leaves the state as it was.

Its parts, each tracked at a wrapping of the arguments:

- `typeFirst_step` and `tracks_firstLoop` (`Check/ElaborationDropCallFirst`).
  The probe restores its state, so it tracks when its typings succeed and
  fail together. The receiver of an in-place method is typed in the type
  phase (`tracks_inTypePhase`).
- `tracks_requireInPlace` and `tracks_rejectCalledVar`.
- `locationArgs_wraps` (`Check/ElaborationDropCallOrder`): the locations
  are the source's once erased (`PassedRel`). That rests on two facts:
  - `tempOrigin_wraps`: a wrapping may point into a temporary exactly where
    its source may;
  - `mayChange_wraps`: a wrapping may be changed through exactly where its
    source may.
- `tracks_exclusive`: overlap depends only on variable and fields
  (`overlaps_strip`).
- `tracks_callOrder` and `tracks_copyLast`.
- A callee with no signature fails at both (`callError_fails`), `len` with
  one argument aside.

## Settled: `typeFirst`'s tolerated error

`typeFirst` catches `noMatchingInit .int` in its typing of a subscript's
other arguments. Tracking says that the two typings fail together, not
with which error. So the step takes `FirstClass`: when both fail, both
errors are that one or neither is.

`FirstClass` is asked only where `typeFirst` runs that typing: a callee
that is a struct's `__getitem__` inferred from a subscript, and not an
in-place method.

In a type-phase state without every check, that error comes only from the
rerun of `rejectIntElem` with every check on (recorded in
[second-pass.md](second-pass.md)). So `FirstClass` is discharged in
part 5, with `IntElemRerun`. Extending that premise so that each rerun
agrees on the class is not enough. `Tracks` does not say which part of the
typing fails first, and at `checkIndex` a list literal's elements are
checked in different orders at the source and at the wrapping. So one
side can fail first with the tolerated error while the other fails first
with another. Part 5 needs a tracking of `typeArg` that keeps the class of
its first error, or another way to discharge `FirstClass`.

## Settled: the reads that only the wrapping makes

Two places of the wrapped check read locations that the source never
reads:

- **Deferred getter loads.** `finishGetterLoads` runs `checkGetterLoads`
  when `gettersHaveCleanup` holds. That is true at a deferred getter call
  wrapped with releases and false at its source. Those loads read each
  argument (`readCaptured`), release the getter's own `pre`, `early` and
  `post`, and read what the getter borrows (`readBorrowingArgs`).
- **`checkPreCall` with no target.** The releases before a call that is
  not deferred are followed by `readBorrowingArgs` with nothing replaced.

In a quiet state, a read fails only on typing or lookup (`Readable`,
`quiet_read`). A release of a place in `releasesIn` keeps the shape
(`Legal`, `end_target`). So the question is whether every location these
reads touch is `Readable` from `Start` and the source's success.

The answer is yes. Every location these reads touch was read
successfully before, in the source's check of the arguments, or is a
release that is `Legal`. Two kinds of earlier read cover them:

- each call rechecks its own arguments (`recheckLocs` in `finishCall`)
  before it loads getters or meets the releases around it;
- a hidden cell is filled by `checkTemp`.

In a quiet state, whether a read succeeds depends only on what `Same` and
`Frame` keep. So the earlier read gives `Readable` at the wrapping too, and
it survives the frame (`Readable.extends`). The rows:

| Argument | What the load reads | Where it was read before |
| --- | --- | --- |
| a place `q` | `q` | the call's `recheckLocs`; `checkArg` gives `[q]` |
| a hidden cell `.temp x v` | `.var x` | its `checkTemp`: `x` visible and owned, of its type |
| a call or method that is no deferred getter | `locsOf` of it | the call's `recheckLocs`; `passExprArg` gives `locOf`'s origins when located, `lateLocs`, which is `locsOf` here, otherwise |
| a deferred getter | its arguments' loads, its own pre-call reads, its releases | the getter's own `recheckLocs`; its releases are in `releasesIn`, so `Legal` |
| a deferred getter borrowed by the enclosing call | `locsOf` of the getter | the enclosing call's `recheckLocs` (located: `locOf`'s origins) |
| `[e]` of `Int`, borrowed | `e`'s loads | `recheckLocs`, through `nestedLocs [e] = lateLocs e` |
| `.temp x [e]`, borrowed | `e`'s loads and `checkTemp x .int` | the source loads it too: `getterHasCleanup` holds for it |
| a literal, transfer, copy, constant or operator | nothing: `locsOf` is empty | |

`gettersHaveCleanup` at the source implies it at the wrapping, by
induction on `Wraps`. So the loads have three cases: neither runs them;
both run them, the wrapping with its releases as an extra; or only the
wrapping runs them. In the last case the loads still release places
(`checkPreCall` and `endDrops` of the getter's `pre`, `early` and
`post`), so they must succeed and keep the shape, from `Legal`, as in the
second case.

**Verdict: by this argument, both close from `Start`.** No fix is needed,
and no counterexample makes the `expr` field false for calls. The
argument is not proved yet. The finish step owes these lemmas:

- a successful `readPlace` gives `Readable` in its state;
- a postcondition of the source's `checkArgs`: the rows above were read,
  or filled, during it. The finish premise supplies that run, and `Same`
  carries the facts to the wrapping;
- `gettersHaveCleanup` is monotone under `Wraps`;
- `strictOrigins`, which `locOf` reads, is the same at a call's check and
  at its load. `Frame` does not keep it, but only `inIndex` sets it, and
  it restores it.

Probes through the real pipeline: each program below is accepted by the
source check and, after elaboration, by the recheck. Each elaborated form
was checked to hold the wrappers:

- a getter whose base dies at the call;
- a transfer passed `var`, next to a getter;
- a reference-returning call passed by value;
- an origin argument in a hidden cell, released before the call;
- a fieldwise-init callee;
- a getter nested in a getter, with a reference as either base or none;
- a borrowed struct argument, directly and through a reference;
- an index that is a reference-returning call;
- getters inside a list literal.

A borrowed one-element literal was not reached: inference made `[r.id]`
a place.

## Settled: the reads that `literalLocs` skips

`recheckLiterals` makes two kinds of read at what a literal argument reads
late (`literalLocs`):

- `readPlace`;
- `requireUnchanged` with the mark after the literal. When a later change
  was recorded, it takes `shapeOf` of the places each one may be
  (`resolvePlace`). That types their indexed parts.

It skips a wrapped literal, whose releases have already run, so the
wrapping makes fewer reads than the source. Skipping is harmless for
`Follows`, because these reads keep the state in a quiet state. For
`Fails`, the source's reads must not fail.

The literal's own recheck read most of the places: those that `checkArgs`
gives each element, and `firstElemLocs`. Two things remain uncovered:

- **`shapeOf` at the resolved places, for every element.** The literal's
  own `requireUnchanged` ran with an earlier mark, which may have seen no
  change and so skipped `shapeOf`. For a place of a reference binding,
  `resolvePlace` rebases it on the binding's origins. No earlier read
  types those: reading the binding only looks their variables up.
- **The first element of a literal with no type expected.** When it is a
  reference-returning call or method, or `[x]` of `Int`, `firstElemLocs`
  reads nothing. `nestedLocs` reads its late places, which are again
  origins resolved through reference bindings.

Both are typed in a reachable state, where a binding's origins have the
binding's shape. `Start` says nothing of them.

- **No counterexample was found.** Two probes passed a typed literal
  holding a reference-returning call through a reference binding, wrapped
  with the release of a dying operand. Both were accepted after
  elaboration. Whether a literal with no type expected can reach a call
  argument at all is not settled here.
- **No fix applies.** Looking through the wrapper in `literalLocs` would
  read places that the literal's releases have already destroyed.

The finish step takes the premise `LiteralReads`: `recheckLiterals`'
reads at each wrapped literal argument succeed at the source. It is
recorded for part 5, with `IntElemRerun` and `FirstClass`. A state
invariant on the origins of reference bindings would discharge it.

## The target

`call_body` holds for any target: the unwrapped check of a call does not
read one. The wrapper step is stated at target `none`. `DropBelow.expr` is
restated to target `none` in the assembly. The statement layer peels the
outer wrapper with `wrapped_call` (decided in
[second-pass.md](second-pass.md)).

## Left in the call step

The finish and wrapper step, as one PR:

- `finishCall` with:
  - `recheckArgs`, through `Located`;
  - `recheckLiterals`, with `LiteralReads`;
  - the getter loads, by the table above and the lemmas it owes;
  - `changedArgs` through `locOf_wraps`;
  - `instCall` and `refResult`.
- The wrapper, in three cases:
  - empty: the body itself;
  - `late` with a deferred getter: no release runs;
  - otherwise: the body with `late := false`, which matters only for a
    deferred getter, then `checkPreCall` with no target (`pre_call`, with
    `Borrows` from the table) and `endDrops` (`end_target`).

`call_body` is kept as groundwork for that step (#584).
