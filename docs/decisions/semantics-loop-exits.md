# Current decisions: `break` and `continue`

This page continues [semantics.md](semantics.md#the-static-checker) with
the state at a loop and the statements `break` and `continue`, which the
model supports since #276. The human ruled on 2026-11-22 (#268) that
they wait for #96's flow parts, so that the flow checks across a loop's
exits are written once.

- The parser reads each as the statement `loopExit`, a simple statement,
  which `;` may follow or separate from another on its line
  ([semantics-parser.md](semantics-parser.md)).
- Outside any loop, either is `notInLoop`
  ([below](#break-and-continue-outside-a-loop)),
  reported with the missing returns
  ([below](#break-and-continue-outside-a-loop)). The point after
  it can still be reached, so a later one is not reported, and the rest
  of the body is still checked.
- Inside a loop, the variables of the scopes it leaves end there, and are
  checked as at the end of a scope. The point after it cannot be reached.
- The state at a loop's next test joins, as two branches do, the state at
  the end of its body with those its `continue` statements leave. So a
  part moved out before a `continue` and not assigned again is a use of
  an uninitialized value at the next iteration's use, as on the pin.
- The state after a loop joins the state its test leaves when it fails
  with those its `break` statements leave, in either check of the body.
  When the test can fail on entry, a variable assigned only on the path
  of a `break` is uninitialized after the loop, and a `mut` parameter or
  an `__init__`'s field moved out before a `break` is
  `uninitializedAtExit`, as on the pin.
- A `break` or a `continue` belongs to the innermost loop around it.
- Values die before it where the pin destroys them
  ([semantics-elaboration.md](semantics-elaboration.md)), and the
  interpreter leaves the body there
  ([semantics-interpreter.md](semantics-interpreter.md)).
- A loop with a literal true test ends normally only at a reachable
  `break` of its own. With a literal false test the body cannot run.

## Range loops

The human requested range loops on 2026-12-01 (#239, #1029).
`for x in range(…):` takes the same one, two or three `Int` arguments,
in the same order, as [list construction](semantics-list-ranges.md).
The header evaluates them once, left to right, reading places after the
later arguments. An argument used for the last time there dies before
the body. A value needed again by the body lives across the loop.

The parser keeps the iterable on the loop head, outside the new scope,
and puts the counter declaration first in the body. The source printer
recovers the `for` from these two parts. Inference takes a copy of the
range in a private cursor (#239). Each loop over a stored range starts
from the fields then in the value. Replacing the range during iteration
leaves this snapshot unchanged. The names begin with `$`, which cannot
occur in an identifier. A fresh name depends on the number of variables
in scope, including the other cursors. The test asks whether the
remaining range has an element. The first declaration in each iteration
takes that element and advances the cursor before a `continue` or a change
through an alias can affect it. This gives the ordinary loop rules for
flow, exits, last uses and cleanup, including in nested loops. Even
`range(0)` has its body checked, and `range(1)` cannot establish a
definite assignment or a required return.

`x` may shadow a name in the header, and `_` discards the element.
Each counter gets its own internal name, even if it shadows nothing.
Otherwise an owned variable of the same name in a separate block
could cause the counter to be destroyed as that variable.
A second declaration in the body is `duplicate`. Assigning to `x`,
updating it in place, or passing it to a `mut` parameter is
`immutablePlace`. An `Int` transfer `x^` leaves it live. On the pin a
direct `ref r = x` or `ref r = x^` can change this iteration's slot,
including via another alias. Two `ref` parameters may borrow `x` in
one call. Passing `r` with `x` or `r` with itself in that call gives
`argumentExclusivity`. A reference returned through a `ref` parameter
passed `x` stays immutable. A reference to `x[0]` would name
a temporary and is `escapingReference`.

The same `IntRange` arithmetic drives both loops and lists. No loop builds
a list or narrows the span to `Int`. A zero step at construction or a step
facing away from the stop gives no elements. Later field writes follow
the [range value rules](semantics-list-ranges.md#stored-ranges).
A `break` can leave a range spanning
all but one of the values of `Int` after a single iteration. An
ill-typed range gives `noMatchingInit`, except for a resolved range
of `Bool`s, whose [numeric constraint](conformance-classes.md#violated-constraints)
fails at instantiation. The body then sees a counter of type `Bool`
during typing, even when its function is never called. An uninitialized
argument or an ill-sized literal is reported before the constraint.
Loop `else` clauses remain #1376 and targets beyond a single name #1379.

## List loops

A loop over a list place, its `__iter__()` or its `__reversed__()`
borrows that list (#1214). The header evaluates the source once.
Each loop starts with a fresh cursor, including the second loop over
a stored iterator. A copy keeps the original extent, direction and
origin. Rebinding requires the same origin and direction. An append
within reserved capacity leaves an existing iterator's extent unchanged.
Constructing a list from a borrowed iterator copies in traversal order.
An array storing an iterator retains its list origin across copies and
transfers. An array literal with iterators from distinct lists has an
element type mismatch. Two from the same list give argument exclusivity.
The variable is an immutable reference to the current element. Even a
`ref` to it cannot change it. Writing through the list can change what
the variable reads. Moving the origin before another read is
`uninitializedUse`. An explicit copy of the element owns its value.

Forward iteration on a transferred list or on a new list such as
`xs.copy()` consumes it. Each step takes the first remaining value.
Its binding is fixed, but a direct `ref` may change the slot and
a transfer may take the value. The remaining elements die together
at the last use of the iterator, which can precede the body of an
iteration that always exits. The yielded value lives until its own
last use. Both traversals advance before the body, even on `continue`.
A reversed traversal borrows even a receiver written with `^`.

See `tests/conformance/list_iteration/` for the two optimization levels,
including the relative order of drops on `break`, `return` and `continue`.

## Reachable flow paths

On 2026-11-22 the human ruled on #265 that the model follows the
compiler on flow checks in code that cannot run. On the pin at both
the default level and `-O0`, a literal Boolean, a comparison of literal
integers or Booleans, arithmetic on integer literals, negation and
`not` can determine a condition. Integer arithmetic retains full
precision. A variable initialized with `False`, a function call and
even `False and True` as a statement condition leave both paths open.
Within `and` or `or`, a deciding literal left operand rules out the
right operand for flow. An uninitialized read in `False and x == 0`
therefore causes no error. A variable on the left still requires a
valid read on the right.

The type pass checks all names and types. Every declared body begins
reachable in the flow pass, including one that is never called. In
either pass, `State.taking` uses `canTake` to restrict the existing
reachability flag. Only paths reaching a join contribute their
initialization and ownership state. A `return` ends its path, even when
another branch can fall through. After `break` or `continue` no statement
in that iteration can add another edge on the same path. An endless
loop with no reachable break satisfies a required return because
control cannot reach the end of the function.

The short path still checks cleanup of live temporaries. The right
operand remains subject to type checks, but nothing in it is instantiated (#346).
[Instantiation](semantics-instantiation.md) starts at `main` and uses
its own test for reachable calls. The broader
[restriction on tests of integers and lists](semantics-comparisons.md)
also remains in place. The pin agrees on the flow outcomes recorded
in `order/flow_reach_*` and in `tests/sweep/loopexit/`.

## The state at a loop

A loop body must leave initialized every part that was initialized
before the loop, and before its condition, which runs again, so a part
the condition moves out must be assigned again (#272); as the compiler
does, the checker reports a body that does not as `uninitializedUse`. A
part uninitialized before the loop may be assigned and moved out in each
iteration. What the body moves out still counts in the next iteration,
which the checker checks again from that state, and after the loop
(#51). A `continue` and a `break` add their states to these joins, as
the list above says.

In nested loops a second visit to the outer body can reach an inner
body from exactly the state of its own second visit. Reuse that result
only when the entire starting state agrees, including the pending exits
and recorded events (#914). The condition still runs each time, and
the first visit still supplies the events after the loop. The theorem
`LoopReplay.run_eq` gives the same first rejection or the same complete
state as `checkBlock`. This avoids a new walk through every inner body
at each level when the joined heads repeat. Different states require
fresh visits.

## `break` and `continue` outside a loop

"'break' is not inside a loop" and "'continue' is not inside a loop" map,
by one pattern matched whole, to the class `notInLoop`, which names the
keyword. The human ruled on 2026-12-09 that both are one new class (#276);
the rejected alternatives were a class per keyword and an existing class
such as `invalidReturn`.

A `break` or a `continue` outside any loop (`notInLoop`) is reported
with the missing returns, in the first stage of the flow phase, before
every use error (#276). In a function, the first reachable one beats a
missing return and a use of an uninitialized value before it, after
every type error of the program. One after a `return`, under a literal
false test or after a loop with no reachable exit is not reported.
A nested loop consumes its own breaks before reachability is tested
in the enclosing block.
