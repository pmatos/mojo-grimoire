import MojoGrimoire.Core.Sine

/-!
Tests of `MojoGrimoire.Core.Sine`: `exp`, `log`, `sin` and `cos` of numbers whose
results the pinned compiler gave, as bits. All four were compared on 20,000
numbers of each of the formats `Float64` and `Float32` and on those of `Float16`.
-/

namespace MojoGrimoireTest.Core.Sine

open MojoGrimoire.Core

/-- Whether the results of the four functions at the number with the bits `x`
have the bits `want`, where `none` stands for a NaN. -/
private def gives (f : FloatFormat) (x : Nat) (want : List (Option Nat)) : Bool :=
  let v := ScalarFloat.ofBits f x
  [some v.exp, some v.log, v.sine? 0, v.sine? 1].zip want |>.all fun (got, want) =>
    match got, want with
    | some y, some bits => y.bits == bits
    | some y, none => y.value.isNaN
    | none, _ => false

#guard gives .float64 4602736521518490095
  [some 4610151719906094201, some 13827675899532646754, some 4602409281856515458, some 4606051954552641475]
#guard gives .float64 13846728628600578988
  [some 4524094069186710365, none, some 13818448350497194244, some 4607060482218313304]
#guard gives .float32 1096003772 [some 1225263079, some 1076185157, some 1058918992, some 1061785750]
#guard gives .float32 3252958845 [some 719709224, none, some 1048549453, some 3212305830]
#guard gives .float16 15699 [some 17298, some 13459, some 15301, some 13209]
#guard gives .float16 17661 [some 22677, some 15982, some 48051, some 13404]

/-- The number in double precision nearest to `x`. -/
private def double (x : Rat) : ScalarFloat := .round .float64 (.finite x)

-- The sine of 131.2944 is close to the middle of two numbers, so it is not known.
#guard ((double 131.2944).sine? 0).isNone
#guard ((double 131.2944).sine? 1).isSome

end MojoGrimoireTest.Core.Sine
