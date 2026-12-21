import MojoGrimoire.Core.Range

/-!
Scalar positions, mathematical counts and the step of an integer
range (#1331). The fields are already values of the element type.
-/

namespace MojoGrimoireTest.Core.Range

open MojoGrimoire.Core

private def lowest (k : IntKind) : Int :=
  if k.signed then -(2 ^ (k.width - 1)) else 0

private def highest (k : IntKind) : Int :=
  lowest k + 2 ^ k.width - 1

-- Both limits belong to this kind. Only the lower one is included.
#guard IntKind.all.all fun k =>
  let b := k.bounds
  let lo := lowest k
  let hi := highest k
  b.lower == lo && b.upper == hi + 1 &&
  b.fits lo && b.fits hi && !b.fits (lo - 1) && !b.fits (hi + 1) &&
  b.position (lo - 1) == hi && b.position (hi + 1) == lo

-- Both unit-step forms can cross the limit after a field write.
-- The two elements appear in the snapshot too, without setting idx.
#guard IntKind.all.all fun k =>
  let lo := lowest k
  let hi := highest k
  let r := IntRange.unit k hi (lo + 1)
  r.length == 2 && r.get? 2 == none &&
  r.advance? k (.live .zero) == some (lo, false) &&
  r.advance? k (.live .sequential) == some (lo, false) &&
  r.advance? k .loop == some (lo, false) &&
  (IntRange.unit k lo (lo + 1)).advance? k .loop == some (lo + 1, false) &&
  (IntRange.unit k (lo + 1) (lo + 1)).advance? k .loop == none &&
  r.foldr k List.cons [] == [hi, lo]

-- A snapshot may span more than one modulus in mathematical
-- positions. Three elements suffice to exercise both directions
-- without allocating a list as long as the element type's span.
#guard IntKind.all.all fun k =>
  let lo := lowest k
  let hi := highest k
  let modulus : Int := 2 ^ k.width
  let up := IntRange.mk (hi - 1) (hi + 2 * modulus + 2) (modulus + 1)
  let down := IntRange.mk (lo + 1) (lo - 2 * modulus - 2) (-(modulus + 1))
  up.foldr k List.cons [] == [hi - 1, hi, lo] &&
  down.foldr k List.cons [] == [lo + 1, lo, hi]

-- A zero-starting range still indexes from zero after a field write.
-- The other unit-step form indexes from the cursor. A strided getter
-- follows the step without testing an end or an exhaustion flag.
#guard IntKind.all.all fun k =>
  let lo := lowest k
  let hi := highest k
  k.rangeIndex 1 == 1 && k.rangeIndex 1 hi == lo &&
  k.rangeIndex 1 (hi - 4) (some 3) == hi - 1 &&
  k.rangeIndex 2 (hi - 4) (some 3) == lo + 1 &&
  k.rangeIndex (-1) lo == hi

-- The full stride can pass the end. Only a wrapped live stride sets
-- the flag. The loop's private position stops at the end instead.
private def crosses (k : IntKind) (start stop step second wrapped : Int) : Bool :=
  match RangeProgression.strided k start stop step with
  | .repeating _ => false
  | .finite r =>
    let last := IntRange.mk second stop step
    r.length == 2 && last.length == 1 &&
    r.foldr k List.cons [] == [start, second] &&
    r.advance? k (.live .strided) == some (second, false) &&
    r.advance? k .loop == some (second, false) &&
    last.advance? k (.live .strided) == some (wrapped, true) &&
    last.advance? k .loop == some (stop, false)

#guard IntKind.all.all fun k =>
  let hi := highest k
  let lo := lowest k
  crosses k (hi - 4) hi 3 (hi - 1) (lo + 1) &&
  (!k.signed || crosses k (lo + 4) lo (-3) (lo + 1) (hi - 1))

#guard (IntRange.mk 6 7 3).advance? .uint8 (.live .strided) == some (9, false)
#guard (IntRange.mk 6 7 3).advance? .uint8 .loop == some (7, false)
#guard (IntRange.mk 3 0 (-4)).advance? .int8 (.live .strided) == some (-1, false)
#guard (IntRange.mk 3 0 (-4)).advance? .int8 .loop == some (0, false)
#guard (IntRange.mk 7 2 1).advance? .uint8 (.live .strided) == none

-- Only a field write can leave a zero stride. There is no request
-- for a length or an unbounded iteration of a repeating range.
private def repeats (k : IntKind) (start stop : Int) (expected : Bool) : Bool :=
  match RangeProgression.strided k start stop 0 with
  | .repeating x => expected && x == start
  | .finite r => !expected && !r.hasNext && (r.advance? k (.live .strided)).isNone

#guard IntKind.all.all fun k =>
  repeats k 1 5 (!k.signed) && repeats k 5 1 k.signed && repeats k 5 5 false

-- The exact distance can exceed the element type even when the count
-- fits Int, as it does up to 64 bits. Inspect individual positions without allocating the range.
#guard IntKind.all.all fun k =>
  let hi := highest k
  let lo := lowest k
  let span := 2 ^ k.width - 1
  let r := IntRange.unit k lo hi
  let byThree := IntRange.mk lo hi 3
  r.length == span && r.get? (span - 1) == some (hi - 1) &&
  byThree.length == (span + 2) / 3 &&
  IntKind.int.bounds.fits byThree.length == (k.width <= 64) &&
  (!k.signed || (IntRange.mk hi lo (-3)).length == byThree.length)

end MojoGrimoireTest.Core.Range
