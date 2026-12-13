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
  So a variable assigned only on the path of a `break` is uninitialized
  after the loop, and a `mut` parameter or an `__init__`'s field moved out
  before a `break` is `uninitializedAtExit`, as on the pin.
- A `break` or a `continue` belongs to the innermost loop around it.
- Values die before it where the pin destroys them
  ([semantics-elaboration.md](semantics-elaboration.md)), and the
  interpreter leaves the body there
  ([semantics-interpreter.md](semantics-interpreter.md)).
- The compiler takes `while True:` to end only at a `break`, and checks
  no code that a constant test makes dead, a `break` outside any loop
  included; the model tests no constant, as Appendix A says (#346).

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
every type error of the program. One after a `return` is not reported;
one in code that a constant test makes dead is, where the compiler
reports none (#346).
