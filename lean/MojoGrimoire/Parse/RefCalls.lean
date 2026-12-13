import MojoGrimoire.Parse.Monad

/-!
A field, an element or a method of a call, such as `f(p).a`, `f(p)[0]` and
`f(p).m()` (#83). The compiler reads the location that a call returning a
reference names. The core calculus has no place rooted at a call, so the
parser binds the call with `ref` right before the statement that holds it,
`ref x = f(p)`, and reads the field, element or method from `x`. That is
the location the call names, and it is read as late as any place is.

The binding makes the call run first in its statement, so the parser makes
it only when nothing with an effect is read before the call: an operand
that is a call, an operator, a transfer or a subscript, which may call a
getter. A source field may fail before a later call, and a computed index
may be read before the assigned value. It rejects the other programs, which are outside the subset, and a
`while` condition, which runs the call at each test, and the right operand
of `and` or `or`, which may not run it. The bound name is one that no
identifier of the source is, so the printed program reads back the same.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The start of the name that binds a call. -/
def refCallPrefix : String := "__call_ref"

/-- Whether `x` is a name that binds a call. -/
def isRefCallName (bound : List Name) (x : Name) : Bool := bound.contains x

/-- The first name from number `k` on that is not in `used`, with its
number; `fuel` above the length of `used` always finds one. -/
def freshRefName (used : List Name) : Nat → Nat → Nat × Name
  | 0, k => (k, refCallPrefix ++ toString k)
  | fuel + 1, k =>
    let x := refCallPrefix ++ toString k
    if used.contains x then freshRefName used fuel (k + 1) else (k, x)

/-- Records that an operand with an effect has been read. -/
def sawEffect : P Unit := modify fun s => { s with refs.effect := true }

/-- Records that a subscript, which may call a getter, has been read. -/
def sawSubscript : P Unit := modify fun s => { s with refs.subscript := true }

/-- Forgets literal subscripts of an assignment's target, whose getters do not
run before its value. -/
def forgetSubscripts : P Unit := modify fun s => { s with refs.subscript := false }

/-- Starts reading the operands of a statement or of a condition. -/
def startOperands : P Unit :=
  modify fun s => { s with refs.effect := false, refs.subscript := false }

/-- Whether nothing with an effect has been read in this statement. -/
def cleanSoFar : P Bool := do
  let r := (← get).refs
  pure (!r.effect && !r.subscript)

/-- The place that stands for the location the call `e` names, when
`clean` says that nothing with an effect was read before the call. The
effects of its arguments are its own, so reading goes on as before it. -/
def bindCall (clean : Bool) (e : Expr) : P Place := do
  unless clean do
    fail "a field, element or method of a call after an operand with an effect, which is outside the subset"
  let r := (← get).refs
  let (k, x) := freshRefName r.used (r.used.length + 1) r.next
  modify fun s => { s with refs.next := k + 1, refs.bound := x :: r.bound,
                           refs.pending := (x, e) :: s.refs.pending,
                           refs.effect := false, refs.subscript := false }
  pure (.var x)

/-- The statements that bind the calls read since the last time, in the
order they run. Each starts at the line of the statement that holds them. -/
def takeCalls : P (List Stmt) := do
  let s ← get
  let calls := s.refs.pending.reverse
  let line := s.lines.head?.getD 0
  set { s with refs.pending := [], lines := List.replicate calls.length line ++ s.lines }
  pure (calls.map fun (x, e) => .refDecl x e)

/-- Fails at a `while` condition that holds a field, element or method of a
call, which would run the call before the loop only. -/
def rejectLoopCalls : P Unit := do
  unless (← get).refs.pending.isEmpty do
    fail "a field, element or method of a call in a `while` condition, which is outside the subset"

end MojoGrimoire.Parse
