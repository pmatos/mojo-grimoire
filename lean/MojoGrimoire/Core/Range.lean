/-!
Integer ranges for `range` and the positions of strided slices. Bounds
are read once. The count and any single element use mathematical integers,
so even a range longer than the largest `Int` can be traversed one element
at a time without building a list (#1029, D-0008).
-/

namespace MojoGrimoire.Core

/-- An arithmetic progression from `start`, stopping before `stop` in the
direction of `step`. A step of zero gives the empty range. -/
structure IntRange where
  start : Int
  stop : Int
  step : Int
  deriving DecidableEq, Repr

/-- The bounds given by the one, two or three arguments of `range`. -/
def IntRange.ofArgs : List Int → Option IntRange
  | [b] => some ⟨0, b, 1⟩
  | [a, b] => some ⟨a, b, 1⟩
  | [a, b, s] => some ⟨a, b, s⟩
  | _ => none

/-- The number of elements, rounding the distance in the direction of
the step up to a whole number of steps and a negative count up to zero. -/
def IntRange.length (r : IntRange) : Nat :=
  if 0 < r.step then ((r.stop - r.start + r.step - 1) / r.step).toNat
  else if r.step < 0 then ((r.start - r.stop - r.step - 1) / -r.step).toNat
  else 0

/-- The element at the zero-based position `i`. Since the position is in
range, the element lies between the bounds and needs no wrapping. -/
def IntRange.get (r : IntRange) (i : Fin r.length) : Int :=
  r.start + (i.val : Int) * r.step

/-- Read just the element at position `i`, or stop at the end of the range. -/
def IntRange.get? (r : IntRange) (i : Nat) : Option Int :=
  if h : i < r.length then some (r.get ⟨i, h⟩) else none

end MojoGrimoire.Core
