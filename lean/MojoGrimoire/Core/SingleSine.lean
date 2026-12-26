import MojoGrimoire.Core.FloatRound

/-!
The sine and the cosine of a number in single precision (#1824, #2048).

The C library computes both in double precision and rounds once at the end. The
steps are those of the function `sincosf` of Arm's optimized routines, which the
library took over: the whole quarters of a turn are taken off, and a polynomial
gives the rest. So every digit is known. Of all numbers below 120, 17 have a sine
or a cosine that depends on the processor, since one step can be rounded once or
twice, and there is no result for them.
-/

namespace MojoGrimoire.Core.SingleSine

/-- The number in double precision that is nearest to `q`. -/
def double (q : Rat) : Rat :=
  match (ScalarFloat.round .float64 (.finite q)).value with
  | .finite x => x
  | _ => 0

/-- A quarter of a turn, half of pi, in double precision. -/
def quarterTurn : Rat := mkRat 0x1921FB54442D18 (2 ^ 52)

/-- The number of quarters of a turn in `x`, to the nearest whole number. -/
def quarters (x : Rat) : Int :=
  let scaled := double (x * mkRat 0x145F306DC9C883 (2 ^ 29))
  let whole := if scaled < 0 then -(-scaled).floor else scaled.floor
  (whole + 2 ^ 23) / 2 ^ 24

/-- The sine of the small angle `z`. -/
def smallSine (z : Rat) : Rat :=
  let square := double (z * z)
  let cube := double (z * square)
  let last := double (mkRat 0x11107605230BC4 (2 ^ 59) - double (square * mkRat 0x1994EB3774CF24 (2 ^ 65)))
  let first := double (z - double (cube * mkRat 0x1555545995A603 (2 ^ 55)))
  double (first + double (double (cube * square) * last))

/-- The cosine of the small angle `z`. -/
def smallCosine (z : Rat) : Rat :=
  let square := double (z * z)
  let fourth := double (square * square)
  let last := double (-mkRat 0x16C087E89A359D (2 ^ 62) + double (square * mkRat 0x199343027BF8C3 (2 ^ 68)))
  let first := double (1 - double (square * mkRat 0x1FFFFFFD0C621C (2 ^ 54)))
  let middle := double (first + double (fourth * mkRat 0x155553E1068F19 (2 ^ 57)))
  double (middle + double (double (fourth * square) * last))

/-- The sine of `x`, a number in single precision, plus `turns` quarters of a turn, if
`x` is below 120 and the result is the same on every processor. -/
def value? (x : Rat) (turns : Nat) : Option Rat := do
  let magnitude := if x < 0 then -x else x
  if magnitude < mkRat 1 (2 ^ 12) then return if turns == 0 then x else 1
  guard (magnitude < 120)
  let n := quarters x
  let k := (n + turns) % 4
  let result (z : Rat) : ScalarFloat :=
    let v := if k % 2 == 0 then smallSine z else smallCosine z
    .round .float32 (.finite (if k < 2 then v else -v))
  -- The product is rounded before it is taken off, or it is not.
  let y := result (double (x - double (n * quarterTurn)))
  guard (y == result (double (x - n * quarterTurn)))
  match y.value with
  | .finite v => some v
  | _ => none

end MojoGrimoire.Core.SingleSine
