# References to calls with releases

When a value dies at a call that returns a reference, elaboration wraps
the call in `withDrops`. So the target of a `ref` binding, or of a
returned reference, may be such a wrapped call. `refTarget` (in
`Check/Ref.lean`) accepted only a place or an unwrapped call. So the
source check accepted `ref e = pick(a, b)` and `return pick(a, b)`, and
`checkElaborated` rejected their elaborations with `notAReference` (#38).
This happened when `a` died at the call in any of three ways:

- passed `var`;
- a `TrivialRegisterPassable` struct passed `read`, which is a copy
  since #566;
- a borrowed local or owned parameter, released once a returned call,
  or a binding's call, is done.

The pinned compiler accepts all 22 such programs, free calls and method
calls alike, and prints `2` (`MojoGrimoireTest/Check/RefTargetDrops.lean`).

`refTarget` now asks `refCall` whether its target is a call checked as a
reference. `refCall` sees through releases at any depth. The wrapped
target is checked and located as a whole (`refLocated`), so its releases
are checked with it. On every other form, `refCall` makes the same choice
as the old match arms. A source program has no `withDrops`
(`Core.SourceProgram`), so no source verdict changes. A wrapped place is
still `notAReference`.

## What step 2 proves

Step 2's statement induction must show that a `ref` binding and a
`return` of a reference to a wrapped call keep the shape of the state
(`TypeCleanup.Same`) that the unwrapped statement leaves. In a quiet state
outside instantiation, the target follows from `wrapped_call` and
`locOf_agrees`, because `refCall` and `locOf` see through the wrapper and
the releases keep the shape. The other checks of the statement read only
names, declared types and access modes, so they agree in any two states
of the same shape. These are `tempOrigin` (by the argument of
`lateCall_agrees`) and `refSubscripts`, and for a `return` also
`locOfAs` and `withinOrigin`'s shapes. A `return` then runs `checkExit`,
which reads ownership records, so it does not agree that way: it belongs
to the flow work of step 3. A returned reference's origins are
parameters passed as locations, so the function owns nothing the call
points into, and `elabReturn` adds no second wrapper.

PR #580 proved the binding case on top of `wrapped_call` (commit
6211ccc6, `Check/ElaborationTypeRef.lean`: `refTarget_wrapped`,
`tempOrigin_agrees`, `refSubscripts_agrees`, `refDecl_wrapped`). The
module was removed before merge under the rule that proof code nothing
uses is deleted. Step 2 writes it again with the statement that consumes
it. Since #552, `refSubscripts` reads `possibleLocation`, which is
`locOfAs` with `subscriptsMutable`, so that lemma follows #552's
`locOfAs`.

## Other call-shape tests

Other checker sites test for an unwrapped call. None of them can turn an
accepted source into a rejected recheck.

- `checkPreCall` (`Ownership.lean`) stays shallow on purpose.
  `elabReturn` and `beforeStore` wrap an operand in an empty `withDrops`
  so that its releases happen after it is read. Looking through that
  wrapper would read the call's borrowed arguments after they die. A
  value return of a reference into a local variable has this shape and
  rechecks (`valueReturn` in the test above).
- `resultCopyLast` (`Pass.lean`) and the retry in `checkSimple`'s
  assignment rethrow on every path of their handlers. So they accept
  exactly when the value check accepts, and the shape test changes only
  the class of an error. On a wrapped call they throw `implicitCopy`
  wherever the unwrapped call throws `implicitCopy` or a misfit. Both are
  errors of the type phase, so a site that excuses by phase treats them
  alike. Three sites tolerate a single class:
  - `typeFirst` (`Pass.lean`) and `lateErrors` (`Pass.lean`) tolerate
    `noMatchingInit Int`, which no misfit here gives: a fit names a
    struct, a list or an array, or is `.call` or `.overload`;
  - `Subscript.lean`'s getter probe tolerates `implicitCopy`, which the
    wrapped form gives at least as often.

  `copyLast` (`Transfer.lean`) catches `implicitCopy` but always
  rethrows. So the recheck is never stricter.
- `checkConstructed` (`Stmt.lean`) skips a wrapped call, which can only
  loosen the recheck.
- `returnsRef` (`Pass.lean`, used at `Binary.lean:204`) is false on a
  wrapper. Then the operand is checked as a value, and the copy is
  required inside the call rather than after the operation. That should
  change only the order of errors. Three programs pin it: `1 + pk(a, n)`,
  where `a` dies at `pk`, which returns a reference to an `Int`. They
  recheck, and the compiler prints `3`. Step 1's expression induction
  must confirm it in general, since this test is on a success path.
