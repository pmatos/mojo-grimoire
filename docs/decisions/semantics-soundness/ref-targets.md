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

## Results

In a quiet state outside instantiation, a wrapped target gives the
accepted unwrapped target's type, origins and mutability. Its releases
keep the shape of the state (`TypeCleanup.refTarget_wrapped`, from
`wrapped_call` and `locOf_agrees`). Two more facts agree in any two
states of the same shape: whether a target may point into a temporary
(`TypeCleanup.tempOrigin_agrees`), and whether it is subscripted as one
that may change (`TypeCleanup.refSubscripts_agrees`). So a `ref` binding
to the wrapped call keeps the shape of the state that the binding to the
call leaves (`TypeCleanup.refDecl_wrapped`). The hypotheses are those of
`wrapped_call`, taken in the state after the target's check. Step 2 of
#38 discharges them with the other statements.

The `return` of a reference uses `refTarget_wrapped` for its target, and
`locOfAs_agrees` and `tempOrigin_agrees` for its other checks. Step 2 of
#38 still has to cover:

- the origins' shapes (`withinOrigin`);
- `checkExit`, which reads ownership records;
- the second, empty wrapper that `elabReturn` adds when the function
  owns a value the call points into.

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
  alike. Three sites catch a single class. `Subscript.lean` and
  `Transfer.lean` tolerate `implicitCopy`, which the wrapped form gives
  at least as often. `typeFirst` tolerates `noMatchingInit Int`, which
  no misfit here gives: a fit names a struct, a list or an array, or is
  `.call` or `.overload`. So the recheck is never stricter.
- `checkConstructed` (`Stmt.lean`) skips a wrapped call, which can only
  loosen the recheck.
- `returnsRef` (`Pass.lean`, used at `Binary.lean:204`) is false on a
  wrapper. Then the operand is checked as a value, and the copy is
  required inside the call rather than after the operation. That should
  change only the order of errors. Three programs pin it: `1 + pk(a, n)`,
  where `a` dies at `pk`, which returns a reference to an `Int`. They
  recheck, and the compiler prints `3`. Step 1's expression induction
  must confirm it in general, since this test is on a success path.
