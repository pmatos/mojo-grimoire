import MojoGrimoireGen.Full.Optional

/-!
The conditional expressions `a if c else b` of the generator over the whole
subset (#1866, #1753).

One stands wherever a value of any type may: its arms are generated as any
value is, so that both have the type, and each counts as evaluated in the
context, where a variable that one arm moves is moved after either. Where a
call borrows a place, and where a `ref` binds one, both arms may be places
that name storage, and then the whole is a place, which refers to both.

The condition reads a variable, since a constant one makes the other arm
dead code. Two shapes are left out: an arm `x^` beside a place, where
nothing moves, which is a likely compiler bug
(`docs/conformance/compiler-bugs/issue-1753.json`), and one arm that is
`None` where no type is expected, which has no common type with the other.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- The expression `a if c else b`. -/
def conditional (c a b : Expr) : Expr := .call "$if" [c, a, b]

/-- The places that the argument `e` refers to: itself, or both arms of a
conditional. -/
def placesOf : Expr → List Place
  | .place p => [p]
  | .call "$if" [_, .place p, .place q] => [p, q]
  | _ => []

/-- Whether the place `p` of the variable `v`, of type `t`, names storage
in an arm: a variable or a parameter, or a field of one, but no reference, no
name that a loop binds, and no `read` parameter of a type passed in a
register. -/
def namesStorage (v : Var) (t : Ty) : Place → Bool
  | .var x => v.roots.isEmpty && !v.element && (v.mutable || !isScalar t || t == .string) &&
      ["v", "u", "p", "xs"].any (x.startsWith ·)
  | .field p _ => namesStorage v .noneType p
  | _ => false

/-- A test that reads a variable: `c`, or else one of the checksum. -/
def readingTest (c : GC Expr) : GC (Option Expr) := do
  let reads (c : Ctx) := c.busy.length + c.locked.length
  let before := reads (← get)
  let e ← c
  if reads (← get) != before then return some e
  if !(← get).sums || (← get).locked.contains accName then return none
  markBusy accName
  pure (some (.binary .eq (.binary .mod (.place acc) (.int 3)) (.int 0)))

/-- `p if c else q` of two places among `places`, of type `t`, which a call
takes by reference or a `ref` binds, with their variables. -/
def conditionalPlace (t : Ty) (c : GC Expr) (places : Ctx → List (Place × Var)) :
    GC (Option (Expr × List Var)) := do
  let some c ← readingTest c | pure none
  let options := (places (← get)).filter fun (p, v) => namesStorage v t p
  let some (p, v) ← choose? options | pure none
  let some (q, w) ← choose? (options.filter (·.1 != p)) | pure none
  pure (some (conditional c (.place p) (.place q), [v, w]))

end MojoGrimoireGen.Full
