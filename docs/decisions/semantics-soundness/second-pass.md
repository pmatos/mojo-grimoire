# The second pass on leaves and places

The second pass of elaboration wraps operations in releases and adds no
binding ([hidden-cells.md](hidden-cells.md)). Its induction for #38,
stopped by the ruling of 2026-12-07 (ADR-2026-12-07-0953), compares the source check of an expression with the check of a wrapping of
it (`TypeCleanup.Wraps`) under one program ([program-swap.md](program-swap.md)).

The statement is `TypeCleanup.DropBelow p n`, the analogue of
`SwapPreservation.SwapBelow`. For each function of the mutual block of
`Check/Expr.lean`, at a wrapping of its argument whose measure
(`5 * size + level`) is below `n`, the wrapped check tracks the source
check (`TypeCleanup.Tracks`) from every start (`TypeCleanup.Start`):

- the start has the same shape as the source state (`Same`), is quiet and
  outside instantiation, and every place that a wrapper in the wrapping
  releases, in the indices of its places too (`releasesIn`), is
  destructible there (`Legal`);
- whenever the source check succeeds, the wrapped one succeeds with the
  same value, in a state of the same shape that keeps the frame of the
  start (`Follows`; `Frame`: bindings, reachability, phase and
  every-check setting);
- whenever the source check fails, the wrapped one fails (`Fails`), not
  necessarily with the same error;
- `checkArg` and `checkArgs` give their places up to the releases in
  their indices, with the same marks (`Located`).

## Failure transfer (item 3a of the plan)

`rejectNoneCopy` catches every failure of its typing probe and takes it
for a type that is not `None`. So where the source probe fails, the
wrapped probe must fail too. A success-to-success induction cannot say
that, and a failure field for `typePlace` and `checkIndex` alone has no
provable step: `typePlace` runs `checkIndex`, which runs `checkExprAs` and
`checkArg` on any index. So failure transfer is a clause of the relation
in every field (`Tracks` = `Follows` and `Fails`), not new fields or a
companion structure. The statement keeps its fields; only the relation
grows.

The clause carries no error class. That is enough for every catching site
of the leaves and places: `rejectNoneCopy` needs only "fails where the
source fails", and `typedFirst`, `copyLast`, `resultCopyLast`,
`rejectAfter` and `rejectMisfit` fail whenever their check fails. The
class is left out on purpose, for two reasons found while proving:

- `rejectIntElem` reruns a check with every check on. There
  `rejectIntLiteral`'s `instThrow` fires `noMatchingInit .int`, which
  `CheckError.phase` ranks as a type-phase error, so the handler rethrows
  it into the quiet state. So `noMatchingInit .int` does reach quiet
  states, and that rerun is outside `Start` (part 5, `Excused`).
- At `checkIndex`, a list-literal index is checked as an argument in the
  source and as a value in its wrapping. The two check the literal's
  elements in different orders, so their first errors need not have the
  same class.

`typeFirst` (it tolerates `noMatchingInit .int`) and `lateErrors` (it
tolerates instantiation-phase errors and `noMatchingInit .int`) do need a
class. They are in the call arm (part 2) and in `rangeList` (part 3). Each
of those steps must show that the tolerated class agrees in its own
probe, or refine the clause for the functions its probe reaches. These
steps are not planned: the human ruled on 2026-12-07 that the general case is tested, not proved (ADR-2026-12-07-0953).

A check of a place on its own (reading, copying, transferring,
subscripting, typing it) is the same check at a wrapping of the place, so
in two states of the same shape it succeeds in one exactly when it
succeeds in the other. Its failure transfers by the existing `Follows`
lemma read the other way round (`Fails.back`).

## What is proved

Step lemmas from `DropBelow` at the step's measure:

- places: `typePlace_step`, `requireOwnOrigin_step`, `indicesOf_step`,
  `checkIndices_step`;
- `checkIndex_step`, every case (below);
- leaves: `int_step`, `bool_step`, `str_step`, `place_step`,
  `transfer_step`, and `cell_step` for a filled hidden cell, the
  scalar-literal arm included;
- `unary_step` and `copy_step`, wrapped or not (`tracks_wrapped`).

`copy_step` uses the failure clause: the probe finds the same type at a
place and at its wrapping, a failure included (`probe_wraps`).

`checkIndex_step` covers every index:

- An index that is a bare place under the index's own wrapper
  (`WrapsInner.placeDrops`) is checked by `checkArg` in the source and as
  the value followed by the `Int` fit of the wrapping. `tracks_placeArg`
  joins them: the place read is the same check, and the fit copies the
  place implicitly when its type is `Int` (`requireImplicitCopy`) and
  fails as the fit does otherwise (`sameSuccess_copyFit`).
- An index of a place that is not a list or an array is checked as an
  `Int` value, and so is its wrapping. In the index's second wrapper
  (`WrapsInner.after`) an empty inner wrapper checks as the operation it
  wraps, a binary operation included (`inner_empty`: both reach the same
  `checkBinaryTemps` operands), and the releases keep the shape
  (`tracks_released`). So the binary index needs no `arith_drops` or
  `logic_drops`.
- An index of a list or an array is checked by `checkArg` when it is a
  place, a list literal or a string, and by `resultCopyLast` otherwise.
  The wrapping takes the same branch (`argForm_wraps`), but for a list
  literal under its own wrapper or under the second wrapper:
  - a literal whose type is not `Int` fits neither (`arg_notInt`,
    `listWraps_notInt`);
  - a literal of `Int`s, of any length, is checked as an argument exactly
    as it is checked as an `Int` value and then fitted (`intArg_same`):
    the misfit of its elements differs only in how it is reported
    (`intElems_fits`), and what it reads late changes nothing
    (`lateLocs_agrees`).

## Three changes to the wrapping relation

`Wraps` described more than elaboration produces. Two facts that
elaboration guarantees are now part of it, and `elabExpr_wraps` and
`elabPlace_wraps` prove them:

- **The index's second wrapper needs a hidden cell (`IndexHeld`, a premise
  of `WrapsPlace.index`).** The wrapper releases `diff temps i.dropped`,
  and an index without hidden cells has no `temps`. So a place or a
  string index never gets it. A list literal can (`#eval` of `elabPlace`
  on `[.temp x (.int 1)]` shows it), so lists are handled by cases instead
  of being excluded. The premise sits on `WrapsPlace.index`, not on
  `WrapsInner.after`, because the right operand of `and` and `or` also
  uses `WrapsInner.after` for releases that are not hidden cells.
- **An assigned index that is a bare place carries that place's own
  releases (`WrapsInner.placeDrops`).** The element is read through the
  place, so the places its place releases run in a single `withDrops`
  around it, before the value. The wrapper is built from the index's own
  `WrapsPlace` instead of re-elaborating it, since the mutual block cannot
  recurse into a place inside an index expression. The hidden-cell second
  wrapper is left out when the setter reads its index after the value (an
  `Int` setter, #127), where the releases before the read are still run.
- **A constant operation has no releases (a premise of `Wraps.unary` and
  `Wraps.arith`).** Its operands use no place (`drops_empty`). With it a
  wrapping is a constant exactly where the source is (`wraps_const`,
  `inner_const_iff`). Without it, the failure clause of `indicesOf` is
  false: a source index `-1` with an unknown base fails at the constant
  check's `placeTy`, while a wrapping whose `-1` is wrapped skips that
  check and succeeds.

## A fix to the checker

`methodUnaryTy` rejected `not` on a struct's `__bool__` test of a type
other than `Bool` only when the test was not wrapped (`boolTest` does not
see through `withDrops`). So the check of an elaborated `not
S.__bool__(s)` with an `Int` result, where `s` dies, accepted what the
source rejects, and the failure clause of `.unary` was false. It now uses
`boolTestOf`, which looks through releases. This changes nothing for a
source program, which has no releases, nor for the recheck of an
accepted one (the test's type is the same in both). `#guard`s are in
`MojoGrimoireTest/Check/BoolTestDrops.lean`. `Logic.lean` still calls
`boolTest` on `and` and `or` operands; see below.

## Typing operands (part 2, first step)

Elaboration wraps a list literal argument, and any call, in the releases
due after it: `f([p.x, 2])`, where `p` dies, becomes
`f(withDrops([p.x, 2], [p]))`. Three typing sites dispatched on the
operand's outer form, so at such a wrapping the field of `DropBelow` was
false as stated:

- `typeArg` typed a wrapped literal with no type in full (an `Array`)
  where the source gives no type (`unknown`) once its elements are typed.
- `ownArgs` typed a wrapped typed literal as a whole, checking its
  elements against its type, where the source types only the elements.
- `holdsStrOrRange` did not see a wrapped call of `range`, so its
  arguments were typed as a call of an unknown function.

The releases around an operand come after it is evaluated, and a typing
probe does not evaluate it, so the fix types an operand without them:
`typeArg` and `ownArgs` peel the wrapper (`typeArg_drops`,
`ownArgs_drops`), and `holdsStrOrRange` looks through it, like
`callForm` and `boolTestOf`. A source program has no releases, so its
check is unchanged. `#guard`s are in
`MojoGrimoireTest/Check/TypeArgDrops.lean`; each failed before the fix.
Peeling in `typeArg` rather than matching one level of wrapper also
covers the second wrapper around the right operand of `and` and `or`
(`typeArg_inner`).

Every consumer of these typings is a probe whose state is restored or
whose failure is already decided, but for two. `typedSimdLeft` (the
type tier of a binary operation) keeps the state after typing its left
operand, so the skipped releases of a wrapped left literal's elements
stay skipped there, which brings the state closer to the source's.
`checkSetter` leaves a literal with no type expected untyped, and the
review of this step found that it did not see one under releases: with
`typeArg` peeling, its typing of such a value would now fail against a
getter's type. It now looks through the wrapper too, so it skips the
value exactly where the source does (`#guard`s in the same file).

With that, `typeArg_step`, `typeArgs_step`, `ownArgs_step` and
`checkArgs_step` are proved (`Check/ElaborationDropArgs`). For
`checkArg`, the place arm is proved given the rerun premise below
(`placeArg_tracks`, `IntElemRerun`), with passing a place by any
convention (`tracks_passPlace`, `Check/ElaborationDropPass`).

### What the rest of part 2 needs (settled before proving)

- **`typeFirst`'s error class.** `typeFirst` tolerates
  `noMatchingInit .int` in its typing of the indices of an inferred
  `S.__getitem__` call. In a type-phase state without every check, that
  error comes only from `rejectIntLiteral`'s `instThrow`, which then
  fires only inside `rejectIntElem`'s every-check rerun (`lenMisfit`
  gives none for `Int`, and no fit `.init .int` is built). So the class
  question for `typeFirst` reduces to the rerun (part 5): the premise
  that the call step takes for a rerun must also say that the rerun
  fails with `noMatchingInit .int` in both checks or in neither.
- **`rejectIntElemArg` in `checkArg`'s place arm.** A place through the
  element of an `Int` passed `mut` or `ref` reruns `checkIndices` with
  every check on, outside `Start`. The place arm takes that rerun's
  tracking as an explicit premise (`IntElemRerun`), discharged by part
  5.
- **The replaceable in-place target: peel, not widen.** `checkPreCall`
  reads the arguments that a callee borrows after an in-place release of
  the target and throws `invalidatedReference` when one overlaps it.
  That cannot follow from an all-`Legal` start, so the `expr` field is
  false for a call wrapper whose `pre` holds the target. Only the
  outermost wrapper sees a target (`checkArg`, `.temp`, the unary and
  binary operands all pass `none`; a directly nested chain of wrappers
  passes it on), so the call step narrows the field to no target, and
  the statement layer peels the outer wrapper with `wrapped_call`,
  `pre_call`/`pre_method`, `Schedule` and `Borrows`. The field still
  quantifies over every target until that step restates it.
- **`checkArg`'s literal arm against a wrapped literal.** A wrapped list
  literal argument takes the value arm (`passExprArg`). Both arms check
  the literal, with fits that differ only in how a misfit is reported,
  so the step is an agreement proof (fit-independence of `checkArgs`,
  `Tracks.ofSame`), not a fix. The `holdsEmpty` arm fails in the source,
  and the wrapped check gives an `Array`, which fits no parameter that
  is not a list or an array.
- `returnsRef`, a misfit's fit and `notPlaceError` only choose the
  error, which the classless clause allows.

## Left in the second pass

- The rest of part 2: `checkArg`, the `.call` arm (with the `len [e]`
  branch for part 3), the `.method` arm, and the call cleanup with the
  outer wrapper peeled; then binary operations, short-circuits, list
  literals and `listInit` (part 3), with the error-class refinement above
  for `lateErrors`; then the assembly of `DropBelow` by strong
  induction.

The review of this step found sites that dispatch on an operand's
outermost form without looking through releases. Each makes a field of
`DropBelow` false as stated, until the site looks through releases (as
`boolTestOf` does) or the field is restated. None changes whether a
source program is accepted:

- `literalElems` checks an element only when it is `.list .unknown _`. With
  `es = [.list .unknown []]` and the inner literal wrapped (as in `[[a]]`
  where `a` dies), the source throws `invalidType` and the wrapping skips
  the element, so `Fails` is false for the field. `literalElems` runs only
  as the typing of `typedFirst`, which needs no `Tracks` of its typing
  (`Tracks.typedFirst`), so part 3 can restate the field or make the site
  look through releases.
- `Logic.lean` lines 141 and 189 call `boolTest`: for `s and t`, structs
  whose `__bool__` gives `Int` and that both die there, the source rejects
  (`missingMethod __mlir_bool__`) and the wrapping accepts. Lines 116 and
  130 (`sameTest`, `leftLacks`) make the wrapping stricter, which breaks
  `Follows`. Line 190 matches `.unary .truth _` without looking through
  releases, so `truth(l) and flag`, where `l` dies, skips `rejectFolded`
  in the wrapping, and `Start` does not fix `folds`. These are for the
  `.binary` step of part 3.
- `lenFirst`, the `len` and `listInit` dispatches and the binary
  operation's own-left match take other branches at a wrapping; part 2
  and part 3 have to show which way each goes. `typeArg`, `ownArgs` and
  `holdsStrOrRange` now look through releases (above), and `returnsRef`
  only chooses the error.

A start requires every released place to be destructible (`Legal`), so
it excludes the replaceable in-place target that a `Schedule` allows. The
elaboration of a call adds that target to the call's own before-call
releases under an assignment through a reference. The statement layer
peels that outer wrapper and checks it with `wrapped_call`, `Schedule`
and `Borrows` (decided above); `Start` is not widened.
