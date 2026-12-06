# The second pass on leaves and places

The second pass of elaboration wraps operations in releases and adds no
binding ([hidden-cells.md](hidden-cells.md)). Its induction for #38
compares the source check of an expression with the check of a wrapping of
it (`TypeCleanup.Wraps`) under one program ([program-swap.md](program-swap.md)).

The statement is `TypeCleanup.DropBelow p n`, the analogue of
`SwapPreservation.SwapBelow`. For each function of the mutual block of
`Check/Expr.lean`, at a wrapping of its argument whose measure
(`5 * size + level`) is below `n`, the wrapped check follows the source
check (`TypeCleanup.Follows`) from every start (`TypeCleanup.Start`):

- the start has the same shape as the source state (`Same`), is quiet and
  outside instantiation, and every place that a wrapper in the wrapping
  releases, in the indices of its places too (`releasesIn`), is
  destructible there (`Legal`);
- whenever the source check succeeds, the wrapped one succeeds with the
  same value, in a state of the same shape that keeps the frame of the
  start (`Frame`: bindings, reachability, phase and every-check setting);
- `checkArg` and `checkArgs` give their places up to the releases in
  their indices, with the same marks (`Located`).

Proved as step lemmas from `DropBelow` at the step's measure:

- places: `typePlace_step`, `requireOwnOrigin_step`, `indicesOf_step`,
  `checkIndices_step`;
- leaves: `int_step`, `bool_step`, `str_step` (integer, Boolean and
  string literals), `place_step`,
  `transfer_step`, and `cell_step` for a filled hidden cell, the
  scalar-literal arm included;
- `unary_step`, wrapped or not. Releases around an operation that is
  neither a call nor a binary operation keep the shape
  (`follows_wrapped`, from `end_target` and `pre_noCall`).

The place layer under them shows that a place and its wrapping have the
same type, root and path once the releases are erased (`stripPlace`).
Reads, copies, transfers (`follows_transfer`), subscripts
(`follows_subscript`, with the invalidation and change records) and the
form type of an operand (`follows_operandTy`, failures included) agree in
two quiet states of the same shape. A wrapped index is a constant only
where the index is the same constant (`const_wraps`), so the wrapped
check runs the same constant bounds or none.

Left in the second pass, as named on #38:

- `checkIndex`. A list-literal index is checked as an argument
  (`checkArg`) in the source. Its wrapping, under its own wrapper or the
  index's second wrapper (`WrapsInner.after`), takes the `resultCopyLast`
  arm. So does a place or a string under the second wrapper, which
  `WrapsInner.after` allows but elaboration never emits: it puts that
  wrapper only around calls and operations. For a literal of one `Int`
  both reach the same check. For any other literal the step needs the
  literal results of part 3 (`rejectIntElems`, `lateLocs` of a wrapping),
  and for a non-`Int` literal the source fails. The step also needs
  `arith_drops` and `logic_drops` with empty schedules for a binary
  index.
- `.copy`. `rejectNoneCopy` catches every failure of its typing probe. If
  the source probe fails, at a place of type `None`, the wrapped probe has
  to fail too. That needs failure transfer for `typePlace` in the type
  phase, which a forward induction alone does not give. So `DropBelow`
  cannot be assembled as stated: it needs a failure-transfer field for
  `typePlace` and `checkIndex`, or a companion induction in the type
  phase. `typeFirst`, which tolerates `noMatchingInit .int`, needs the
  same for an error class.
- Calls, methods, binary operations, list literals and `listInit`, then
  the assembly of `DropBelow` by strong induction.

A start requires every released place to be destructible (`Legal`), so
it excludes the replaceable in-place target that a `Schedule` allows. The
elaboration of a call adds that target to the call's own before-call
releases under an assignment through a reference. The statement layer
therefore peels that outer wrapper and checks it with `wrapped_call`,
`Schedule` and `Borrows`, or part 2 widens `Start` for it.

These proofs needed no change to the checker. The form-dispatch
differences met so far are all at `checkIndex`, which is not proved yet:
the list-literal index, a place or a string under the second wrapper, and
a binary operation inside the empty inner wrapper.
