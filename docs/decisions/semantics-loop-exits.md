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
operand remains subject to type checks and instantiation (#346).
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
