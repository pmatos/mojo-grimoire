import MojoGrimoire.Core.Library

/-!
The limits and the parts of numbers, and the order of their bytes (#2079), as
declarations in the language itself (`tests/sweep/numerics/README.md`).

The functions of `std.utils.numerics` take a `DType` in brackets, so each is one
declaration for every type of numbers. A condition on the type is a
`comptime assert`, which a program that calls the function for another type
violates.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- `max_finite` or `min_finite`, the function `f`: the member of that name of the
type of the numbers, and for truth values `greatest`. -/
def finiteLimitSource (f : Name) (greatest : Bool) : String := s!"
def {f}[dtype: DType]() -> Scalar[dtype]:
    comptime if dtype == DType.bool:
        return rebind[Scalar[dtype]](Scalar[DType.bool]({if greatest then "True" else "False"}))
    else:
        return Scalar[dtype].{f}
"

/-- `max_or_inf` or `min_or_neg_inf`, the function `f`: the member `m` of the type of
the numbers. With `floats` set it is `inf` or `neg_inf`, for floating-point
numbers alone. -/
def limitSource (f : Name) (m : String) (floats : Bool) : String := s!"
def {f}[dtype: DType]() -> Scalar[dtype]:
" ++ (if floats then "    comptime assert dtype.is_floating_point()\n" else "") ++ s!"    return Scalar[dtype].{m}
"

/-- `nan`: what is left of an infinity when it is taken from itself. -/
def nanSource : String := "
def nan[dtype: DType]() -> Scalar[dtype]:
    comptime assert dtype.is_floating_point()
    return Scalar[dtype].MAX - Scalar[dtype].MAX
"

/-- `get_accum_type`: the type to add up numbers of the type `dtype` in. -/
def accumulationSource : String := "
def get_accum_type[dtype: DType, *, preferred_accum_type: DType = DType.float32]() -> DType:
    if dtype == DType.bfloat16 or dtype == DType.float16:
        return preferred_accum_type
    return dtype
"

/-- `FPUtils`: the parts of a floating-point number as they lie in its bits, from
the least: the fraction, the exponent and the sign. The masks are of the type
`Int`, whose sign is that of 64 bits, also for a shorter number. -/
def floatPartsSource : String :=
  let width (m : String) (f16 bf16 f32 f64 : Nat) := s!"
    @staticmethod
    def {m}() -> Int:
        comptime assert Self.dtype.is_floating_point()
        comptime if Self.dtype == DType.float64:
            return {f64}
        elif Self.dtype == DType.float32:
            return {f32}
        elif Self.dtype == DType.float16:
            return {f16}
        elif Self.dtype == DType.bfloat16:
            return {bf16}
        else:
            _outside(\"the parts of a number of 8 bits\")
            return 0
"
  let constant (m value : String) := s!"
    @staticmethod
    def {m}() -> Int:
        return {value}
"
  let part (m type value : String) := s!"
    @staticmethod
    def {m}(value: Scalar[Self.dtype]) -> {type}:
        return {value}
"
  "
struct FPUtils[dtype: DType]:" ++
    width "mantissa_width" 10 7 23 52 ++ width "exponent_width" 5 8 8 11 ++
    constant "max_exponent" "1 << (Self.exponent_width() - 1)" ++
    constant "exponent_bias" "Self.max_exponent() - 1" ++
    constant "sign_mask" "1 << (Self.exponent_width() + Self.mantissa_width())" ++
    constant "mantissa_mask" "(1 << Self.mantissa_width()) - 1" ++
    constant "exponent_mask" "~(Self.sign_mask() | Self.mantissa_mask())" ++
    constant "exponent_mantissa_mask" "~Self.sign_mask()" ++ "
    @staticmethod
    def quiet_nan_mask() -> Int:
        _outside(\"the mask of a NaN that signals nothing\")
        return 0
" ++
    -- As a signed number of its width: a negative one has all higher bits set.
    part "bitcast_to_integer" "Int"
      "Int(value.to_bits()) - ((Int(value.to_bits()) & Self.sign_mask()) << 1)" ++
    part "get_exponent_biased" "Int"
      "(Self.bitcast_to_integer(value) >> Self.mantissa_width()) & ((1 << Self.exponent_width()) - 1)" ++
    part "get_exponent" "Int"
      "(Self.bitcast_to_integer(value) & Self.exponent_mask()) >> Self.mantissa_width()" ++
    part "get_mantissa" "Int" "Self.bitcast_to_integer(value) & Self.mantissa_mask()" ++
    part "get_sign" "Bool" "Self.bitcast_to_integer(value) & Self.sign_mask() != 0"

/-- `Endian`: the order of the bytes of a number in memory, from the least one or
from the greatest. The machine puts the least one first. -/
def endianSource : String := "
enum Endian(Equatable, ImplicitlyCopyable, Writable, Hashable):
    case big
    case little

    @staticmethod
    def native() -> Self:
        return Self.little

    def write_to(self, mut writer: Some[Writer]):
        writer.write(\"Endian.\", \"big\" if self == Self.big else \"little\")

    def write_repr_to(self, mut writer: Some[Writer]):
        self.write_to(writer)
"

/-- The texts of this module by the names that they declare. -/
def numericSources : List (Name × String) :=
  [("max_finite", finiteLimitSource "max_finite" true), ("min_finite", finiteLimitSource "min_finite" false),
   ("max_or_inf", limitSource "max_or_inf" "MAX" false), ("min_or_neg_inf", limitSource "min_or_neg_inf" "MIN" false),
   ("inf", limitSource "inf" "MAX" true), ("neg_inf", limitSource "neg_inf" "MIN" true), ("nan", nanSource),
   ("get_accum_type", accumulationSource), ("FPUtils", floatPartsSource), ("Endian", endianSource)]

end MojoGrimoire.Parse
