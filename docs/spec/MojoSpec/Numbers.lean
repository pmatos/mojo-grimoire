import VersoManual
import MojoSpecSite.ReadableElab
import MojoSpec.Core.Integer
import MojoSpec.Core.IntegerOps
import MojoSpec.Core.Number
import MojoSpec.Core.Float
import MojoSpec.Core.FloatRound
import MojoSpec.Core.FloatNumeric
import MojoSpec.Core.FloatOps
import MojoSpec.Core.FloatPowerInt
import MojoSpec.Core.FloatPowerLog
import MojoSpec.Core.FloatPowerExp
import MojoSpec.Core.FloatPower
import MojoSpec.Core.Sine
import MojoSpec.Core.SingleSine
import MojoSpec.Core.ExactMath
import MojoSpec.Core.FloatPrint
import MojoSpec.Core.FloatSpecial
import MojoSpec.Core.FloatOperands
import MojoSpec.Core.BitFunctions
import MojoSpec.Core.NumberFunctions
import MojoSpec.Core.SpreadLanes
import MojoSpec.Core.Vector
import MojoSpec.Core.Length

open Verso.Genre Manual
open MojoSpecSite

set_option pp.rawOnError true

/-!
The chapter on numbers. It imports and includes the section of each
module of its area, in reading order, so that a new section changes only this
chapter (#525).
-/

#doc (Manual) "Numbers" =>

A number has a type, which says how many bits it has and what they mean. This
chapter gives the values of each number type, the conversions between them, and
what each operation and function gives, bit for bit, also for vectors of
numbers.

{includeReadable "." MojoGrimoire.Core.Integer "Scalar integer types and conversions" MojoSpec.Core.Integer (level := 1)}

{includeReadable "." MojoGrimoire.Core.IntegerOps "Scalar integer operations" MojoSpec.Core.IntegerOps (level := 1)}

{includeReadable "." MojoGrimoire.Core.Number "Number types" MojoSpec.Core.Number (level := 1)}

{includeReadable "." MojoGrimoire.Core.Float "Floating-point values" MojoSpec.Core.Float (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatRound "Rounding and numeric conversions" MojoSpec.Core.FloatRound (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatNumeric "Floating-point signs and comparisons" MojoSpec.Core.FloatNumeric (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatOps "Floating-point arithmetic" MojoSpec.Core.FloatOps (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatPowerInt "Integer powers of floating-point numbers" MojoSpec.Core.FloatPowerInt (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatPowerLog "Logarithms for powers" MojoSpec.Core.FloatPowerLog (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatPowerExp "Exponentials for powers" MojoSpec.Core.FloatPowerExp (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatPower "Floating-point exponents" MojoSpec.Core.FloatPower (level := 1)}

{includeReadable "." MojoGrimoire.Core.Sine "Exponentials and sines" MojoSpec.Core.Sine (level := 1)}

{includeReadable "." MojoGrimoire.Core.SingleSine "Sines in single precision" MojoSpec.Core.SingleSine (level := 1)}

{includeReadable "." MojoGrimoire.Core.ExactMath "Exact results" MojoSpec.Core.ExactMath (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatPrint "Printing floating-point numbers" MojoSpec.Core.FloatPrint (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatSpecial "Four-bit and exponent-only floating-point values" MojoSpec.Core.FloatSpecial (level := 1)}

{includeReadable "." MojoGrimoire.Core.FloatOperands "Choosing floating-point operands" MojoSpec.Core.FloatOperands (level := 1)}

{includeReadable "." MojoGrimoire.Core.NumberFunctions "Functions of numbers" MojoSpec.Core.NumberFunctions (level := 1)}

{includeReadable "." MojoGrimoire.Core.Vector "Vectors of numbers" MojoSpec.Core.Vector (level := 1)}

{includeReadable "." MojoGrimoire.Core.SpreadLanes "Numbers with gaps between them" MojoSpec.Core.SpreadLanes (level := 1)}

{includeReadable "." MojoGrimoire.Core.Length "The type of a number of lanes" MojoSpec.Core.Length (level := 1)}

{includeReadable "." MojoGrimoire.Core.BitFunctions "Functions of the bits of an integer" MojoSpec.Core.BitFunctions (level := 1)}
