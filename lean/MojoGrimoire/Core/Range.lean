import MojoGrimoire.Core.Quick.Integer
import MojoGrimoire.Core.RangeType

/-!
Integer ranges for `range` and the positions of strided slices. Bounds
are read once. The count and any single element use mathematical integers,
so even a range longer than the largest `Int` can be traversed one element
at a time without building a list (#1029, D-0008). Positions written
back to a cursor or emitted as elements use the range's scalar type.
The fields of a live range are already values of that type (#1331).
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
range, the mathematical position lies between the bounds. -/
def IntRange.get (r : IntRange) (i : Fin r.length) : Int :=
  r.start + (i.val : Int) * r.step

/-- Read just the element at position `i`, or stop at the end of the range. -/
def IntRange.get? (r : IntRange) (i : Nat) : Option Int :=
  if h : i < r.length then some (r.get ⟨i, h⟩) else none

/-- A unit-step cursor stops on equality. After a field write the
end can lie behind the position. Count through the wrap by lifting
that end by one modulus (D-0032). -/
@[inline] def IntRange.unit (k : IntKind) (start stop : Int) : IntRange :=
  ⟨start, if stop < start then stop + 2 ^ k.width else stop, 1⟩

/-- A live range can repeat indefinitely after a write to its stride. -/
inductive RangeProgression where
  | finite (bounds : IntRange)
  | repeating (value : Int)

/-- Read a strided cursor whose exhaustion flag is clear. Construction
normalizes a zero step, but a write can set it to zero. A signed zero
then tests the descending bounds and an unsigned zero the ascending
bounds. The position stays put while that test holds. -/
def RangeProgression.strided (k : IntKind) (start stop step : Int) : RangeProgression :=
  if step == 0 && (if k.signed then stop < start else start < stop) then .repeating start
  else .finite ⟨start, stop, step⟩

/-- The interval of values for a particular element type, including
the lower limit and excluding the upper one. -/
structure IntBounds (k : IntKind) where private mk ::
  lower : Int
  upper : Int

/-- Compute both limits together so a fixed kind can reuse them on
each step, including the negative lower limit of a signed type. -/
@[noinline] def IntKind.bounds (k : IntKind) : IntBounds k :=
  if k.signed then
    let limit : Int := 2 ^ (k.width - 1)
    ⟨-limit, limit⟩
  else ⟨0, 2 ^ k.width⟩

/-- Whether a mathematical integer can be stored in this type unchanged. -/
@[inline] def IntBounds.fits {k : IntKind} (b : IntBounds k) (n : Int) : Bool :=
  b.lower ≤ n && n < b.upper

/-- A position in the element type. Keep a value already in range. -/
@[inline] def IntBounds.position {k : IntKind} (b : IntBounds k) (n : Int) : Int :=
  if b.fits n then n else (ScalarInt.ofInt k n).toInt

/-- Collect a finite snapshot in order, wrapping each element to its
type. Check the bounds once, outside the fold. If both fit then every
position already fits, even when there are many elements. -/
@[inline] def IntRange.foldr {α : Type} (r : IntRange) (k : IntKind)
    (f : Int → α → α) (acc : α) : α :=
  let bounds := k.bounds
  let startFits := bounds.fits r.start
  if startFits && bounds.fits r.stop then
    -- Avoid calling even the identity conversion on every element.
    Fin.foldr r.length (fun i xs => f (r.get i) xs) acc
  else
    -- A unit-step end lifted by one modulus needs at most one
    -- subtraction. Other mathematical bounds use the full conversion.
    let modulus := bounds.upper - bounds.lower
    if startFits && bounds.fits (r.stop - modulus) then
      Fin.foldr r.length (fun i xs =>
        let n := r.get i
        f (if n < bounds.upper then n else n - modulus) xs) acc
    else
      Fin.foldr r.length (fun i xs => f (bounds.position (r.get i)) xs) acc

/-- Indexing uses the origin and any explicit stride even outside
the remaining range. The single-argument form always has origin zero. -/
@[inline] def IntKind.rangeIndex (k : IntKind) (i : Int) (start : Int := 0)
    (step : Option Int := none) : Int :=
  let offset := match step with
    | none => i
    | some s => i * s
  k.bounds.position (start + offset)

/-- Whether a finite progression has an element left. -/
def IntRange.hasNext (r : IntRange) : Bool :=
  (0 < r.step && r.start < r.stop) || (r.step < 0 && r.stop < r.start)

/-- A live cursor exposes its position and, for strides, its exhaustion
flag. A loop consumes a private copy and only needs the position. -/
inductive RangeCursor where
  | live (form : RangeForm)
  | loop

/-- The next position and whether to set the exhaustion flag, or no
step at the end. A live cursor adds the whole step. A loop lands on
the bound when that step would pass it. Only a wrapped live stride
sets the flag. -/
@[inline] def IntRange.advance? (r : IntRange) (k : IntKind) (cursor : RangeCursor) : Option (Int × Bool) :=
  if !r.hasNext then none
  else
    let sum := r.start + r.step
    let target := match cursor with
      | .live _ => sum
      | .loop => if 0 < r.step then min sum r.stop else max sum r.stop
    let next := k.bounds.position target
    some (next, (cursor matches .live .strided) && next != sum)

end MojoGrimoire.Core
