import MojoGrimoire.Core.FloatOps

/-!
Ranges of floating-point numbers, which have two endpoints and a step
(#1028). The number of elements is found first, and each element is then
computed from the start. Adding the step again and again would round at
every element.
-/

namespace MojoGrimoire.Core

/-- The endpoints and the step of a range, all of one format. -/
structure FloatRange where
  start : ScalarFloat
  stop : ScalarFloat
  step : ScalarFloat

/-- The number of elements: the distance divided by the step, rounded up,
where the difference and the quotient are both rounded to the format. A
negative number is zero, and a zero step gives none. There is no result
when the quotient is not a number or is infinite. -/
def FloatRange.count? (r : FloatRange) : Option Int :=
  if !r.step.value.toBool then some 0 else
  let round (x : FloatNumber) := (ScalarFloat.round r.start.format x).value
  let steps := round ((round (r.stop.value.add r.start.value.neg)).div r.step.value)
  if FloatCmp.le.eval steps (.finite 0) then some 0
  else match steps with
    | .finite q => some q.ceil
    | _ => none

/-- The element at the position `i`, itself rounded to the format: the
product with the step and the sum with the start round once, together. -/
def FloatRange.element (r : FloatRange) (i : Int) : ScalarFloat :=
  let f := r.start.format
  .round f (((ScalarFloat.ofIntLiteral f i).value.mul r.step.value).add r.start.value)

/-- The result of the subscript `i`, whose product rounds before the sum.
In the formats of more than 16 bits, that is the result where the bounds
are constants, and elsewhere the element at `i` is. There is no result when
the two differ. -/
def FloatRange.index? (r : FloatRange) (i : Int) : Option ScalarFloat :=
  let f := r.start.format
  let product := ScalarFloat.round f ((ScalarFloat.ofIntLiteral f i).value.mul r.step.value)
  let x := ScalarFloat.round f (product.value.add r.start.value)
  if f.width == 16 || x == r.element i then some x else none

end MojoGrimoire.Core
