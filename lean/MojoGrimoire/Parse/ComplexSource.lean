import MojoGrimoire.Core.HelperNames
import MojoGrimoire.Core.Library

/-!
Complex numbers, `std.complex` (#2507), as declarations in the language itself.

A number is a struct of two vectors, its real and its imaginary parts. Where a
product is added to something, the two steps are one operation that rounds once,
`fma`, and which product that is decides the last digit of a result. The rule is
in `tests/sweep/complex/README.md`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- `ComplexSIMD[t, n]`: `n` complex numbers whose parts are of the type `t`. -/
def complexSource : String := "
struct ComplexSIMD[dtype: DType, length: SIMDLength](Equatable, TrivialRegisterPassable, Writable):
    comptime type = Self.dtype
    comptime element_type = SIMD[Self.dtype, Self.length]
    var re: Self.element_type
    var im: Self.element_type

    def __init__(out self, re: SIMD[Self.dtype, Self.length], im: SIMD[Self.dtype, Self.length] = 0):
        self.re = re
        self.im = im

    def __init__(out self, *, from_interleaved: SIMD[Self.dtype, 2 * Self.length]):
        self.re = 0
        self.im = 0
        for i in range(Self.length):
            self.re[i] = from_interleaved[2 * i]
            self.im[i] = from_interleaved[2 * i + 1]

    def __init__(out self, *, from_deinterleaved: SIMD[Self.dtype, 2 * Self.length]):
        self.re = 0
        self.im = 0
        for i in range(Self.length):
            self.re[i] = from_deinterleaved[i]
            self.im[i] = from_deinterleaved[Self.length + i]

    def __add__(self, rhs: Self) -> Self:
        return Self(self.re + rhs.re, self.im + rhs.im)

    def __sub__(self, rhs: Self) -> Self:
        return Self(self.re - rhs.re, self.im - rhs.im)

    def __mul__(self, rhs: Self) -> Self:
        return Self(self.re.fma(rhs.re, -(self.im * rhs.im)), self.re.fma(rhs.im, self.im * rhs.re))

    def __mul__(self, rhs: Scalar[Self.dtype]) -> Self:
        return Self(self.re * rhs, self.im * rhs)

    def __rmul__(self, lhs: Scalar[Self.dtype]) -> Self:
        return Self(self.re * lhs, self.im * lhs)

    def __imul__(mut self, rhs: Self):
        self = self * rhs

    def __imul__(mut self, rhs: Scalar[Self.dtype]):
        self = self * rhs

    def __truediv__(self, rhs: Self) -> Self:
        var size = rhs.squared_norm()
        return Self(self.re.fma(rhs.re, self.im * rhs.im) / size, self.im.fma(rhs.re, -(self.re * rhs.im)) / size)

    def __neg__(self) -> Self:
        return Self(-self.re, -self.im)

    def __eq__(self, rhs: Self) -> Bool:
        return self.re == rhs.re and self.im == rhs.im

    def conj(self) -> Self:
        return Self(self.re, -self.im)

    def squared_norm(self) -> SIMD[Self.dtype, Self.length]:
        return self.re.fma(self.re, self.im * self.im)

    def norm(self) -> SIMD[Self.dtype, Self.length]:
        return _complexRoot(self.squared_norm())

    def __abs__(self) -> SIMD[Self.dtype, Self.length]:
        return self.norm()

    def fma(self, b: Self, c: Self) -> Self:
        return Self(self.re.fma(b.re, -(self.im.fma(b.im, -c.re))), self.re.fma(b.im, self.im.fma(b.re, c.im)))

    def squared_add(self, c: Self) -> Self:
        return Self(self.re.fma(self.re, self.im.fma(-self.im, c.re)), self.re.fma(self.im + self.im, c.im))

    def write_to(self, mut writer: Some[Writer]):
        comptime if Self.length > 1:
            writer.write(\"[\")
        for i in range(Self.length):
            if i != 0:
                writer.write(\", \")
            writer.write(self.re[i])
            if self.im[i] != 0:
                writer.write(\" + \", self.im[i], \"i\")
        comptime if Self.length > 1:
            writer.write(\"]\")

    def write_repr_to(self, mut writer: Some[Writer]):
        writer.write(\"ComplexSIMD\", \"[\", Self.dtype, \", \", Int(Self.length), \"]\", \"(\")
        self.write_to(writer)
        writer.write(\")\")
"

/-- The function `abs` of `std.complex`, under the name `complexAbs`. -/
def complexAbsSource : String := "
def " ++ complexAbs ++ "(x: ComplexSIMD[...]) -> SIMD[x.dtype, x.length]:
    return x.__abs__()
"

/-- The short names of the complex numbers with one lane, by name. -/
def complexShortNames : List (Name × String) :=
  [("ComplexScalar", "
comptime ComplexScalar = ComplexSIMD[..., length=1]
"), ("ComplexFloat32", "
comptime ComplexFloat32 = ComplexSIMD[DType.float32, 1]
"), ("ComplexFloat64", "
comptime ComplexFloat64 = ComplexSIMD[DType.float64, 1]
")]

end MojoGrimoire.Parse
