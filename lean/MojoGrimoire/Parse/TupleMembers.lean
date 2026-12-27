import MojoGrimoire.Parse.Hashing
import MojoGrimoire.Parse.TupleTypes

/-!
The methods that make a tuple of the elements of others (#1332): `t.reverse()`
has those of `t` from the last to the first, and `t.concat(u)` those of `t` and
then those of `u`. Both take the tuples, and move each element once, in the order of the
result. So a tuple that a variable holds is copied implicitly there, or
given away: `t^.concat(u^)`. Each type of tuples has a function of its own.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What the receiver `p` of a method that takes it gives: the value of a call,
the place that `p^` moves out of, or a copy. -/
def takenReceiver : Place → Expr
  | .deref _ e => e
  | .transferred p => .transfer p
  | p => .place p

/-- The call of the method `m` of the tuple `p` of the type `t` with the
arguments `typed`, looked at only when `m` makes a tuple of its elements. -/
def tupleCall? (prog : Program) (p : Place) (t : Ty) (m : Name) (typed : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  let ts ← tupleTypes? prog t
  guard (["reverse", "concat", "__getitem__", "deinit_with"].contains m)
  -- The name of the function says how many elements each tuple has, by a type of arrays.
  let made (f : Name) (given : List Ty) (result : Ty) (ns : List Nat) (es : List Expr) : Expr × Option Ty :=
    (.call (functionName f ((given ++ [result] ++ ns.map (Ty.array .int ·)).map Print.tyText)) (takenReceiver p :: es), some result)
  let args := typed.get
  match m, args with
  | "reverse", _ :: _ => some (.call (misboundCallee .extra) (args.map (·.1)), none)
  -- A subscript with nothing in its brackets.
  | "__getitem__", [] => some (.call (misboundCallee (.missing "idx")) [], none)
  | "concat", [] => some (.call (misboundCallee (.missing "other")) [], none)
  | "concat", _ :: _ :: _ => some (.call (misboundCallee .extra) (args.map (·.1)), none)
  -- Only a function that is generic over the position of an element fits, which has no type on its own.
  | "deinit_with", [] => some (.call (misboundCallee (.missing "deinit_func")) [], none)
  | "deinit_with", [(e, some _)] => some (.call chainMisfit [e], none)
  | "reverse", [] => some (made "tupleReversed" [t] (tupleOf ts.reverse) [ts.length] [])
  | "concat", [(e, some u)] => match tupleTypes? prog u with
    | some us => some (made "tupleJoined" [t, u] (tupleOf (ts ++ us)) [ts.length, us.length] [e])
    -- What is no tuple has no elements to give.
    | none => if undeclaredIn prog u then none else some (.list (.list (literalTy 0)) [], none)
  | _, _ => none

end MojoGrimoire.Parse
