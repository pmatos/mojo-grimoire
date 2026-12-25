import MojoGrimoire.Core.Foreign
import MojoGrimoire.Core.Library
import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Check.NumberCalls

/-!
The parsing of the orderings of atomic operations (#2069): `a.load[ordering =
Ordering.acquire]()` and `fence[Ordering.release]()`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Reads the ordering in brackets after the operation `m` of an `Atomic`, or
after `fence`, and gives its number: `Ordering.acquire`, or `.acquire` where
the name of the parameter says what it is (#2069). -/
def orderingArgument (m : Name) : P Int := do
  expectSym "["
  if m != "fence" then
    expectKw "ordering"
    expectSym "="
  if !(← atSym ".") then expectKw "Ordering"
  expectSym "."
  let some (.ident x) ← peek | fail "expected the name of an ordering"
  let _ ← next
  expectSym "]"
  let some k := orderings.lookup x | fail s!"outside the subset: the ordering `{x}`"
  if (m == "load" && (k == 2 || k == 3)) || (m == "store" && (k == 1 || k == 3)) || (m == "fence" && k == 0) then
    fail s!"outside the subset: `{m}` with the ordering `{x}`"
  pure k

/-- Whether the ordering of the operation `m` of an `Atomic` comes next. A name
that is no ordering is read as an index, as `Ordering` has no such member. -/
def orderingNext (m : Name) : P Bool := do
  if !(atomicOperations.contains m && (← atSym "[") && (← peek2) == some (.ident "ordering")) then return false
  let last : Option Tok := ((← get).toks.takeWhile (·.tok != .sym "]")).getLast?.map (·.tok)
  let some (.ident x) := last | return true
  pure (orderings.lookup x).isSome

/-- Whether the name `x`, which comes next, is `fence` of the library. -/
def fenceNext (x : Name) : P Bool := do
  pure (x == "fence" && (← get).imports.contains x && !(← get).locals.contains x)

/-- Reads `fence[Ordering.x]()`, whose callee is a function of numbers. -/
def fenceCall : P Expr := do
  let _ ← next
  let k ← if ← atSym "[" then orderingArgument "fence" else pure 4
  expectSym "("
  expectSym ")"
  pure (.call (numberCallee "fence" (.int .int)) [.int k])

end MojoGrimoire.Parse
