import MojoGrimoire.Driver.Main

/-!
Tests of `DType` as a value (#2052), from the probes `dt_*` of
`tests/sweep/number-generic/`. Each verdict is the pinned compiler's, but for
the programs outside the subset.
-/

namespace MojoGrimoireTest.Comptime.DTypeValues

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints, or the class of its error and the
declaration that it is in. -/
private def result (source : String) : Except (String × String) (List String) :=
  let bad (r : Rejection) := .error (CheckError.className r.error, r.decl)
  match parseSubset source with
  | .error (.rejected r) => bad r
  | .error (.syntax e) => .error ("syntax", e.message)
  | .error (.outside o) => .error ("outside", o.message)
  | .ok prog => match run prog 100000 with
    | .rejected r => bad r
    | .finished out => .ok out
    | _ => .error ("stopped", "")

private def prints (source : String) (out : List String) : Bool := (result source).toOption == some out

private def rejected (source error decl : String) : Bool :=
  match result source with
  | .error e => e == (error, decl)
  | .ok _ => false

private def outside (source : String) : Bool := (result source) matches .error ("outside", _)

-- Values of `DType` in the running program.
#guard prints "def main():
    print(DType.int8, DType.float64, DType.bool, DType.int, DType.uint)
"
  ["int8 float64 bool int uint"]

#guard prints "def main():
    var d = DType.int8
    print(d, d == DType.int8, d != DType.int8)
"
  ["int8 True False"]

#guard prints "def main():
    var a = DType.int8
    var b = a
    a = DType.int16
    print(a, b)
"
  ["int16 int8"]

#guard prints "@fieldwise_init
struct S:
    var d: DType
def main():
    var s = S(DType.int8)
    print(s.d)
    s.d = DType.int16
    print(s.d)
"
  ["int8", "int16"]

#guard prints "def f(d: DType) -> String:
    if d == DType.int8:
        return \"i8\"
    return String(d)
def main():
    print(f(DType.int8), f(DType.float16))
"
  ["i8 float16"]

#guard prints "def f(n: Int) -> DType:
    if n == 1:
        return .int8
    return .float32
def main():
    print(f(1), f(2))
"
  ["int8 float32"]

#guard prints "def main():
    var l = [DType.int8, DType.bool]
    print(l)
    print(DType.int8 in l)
"
  ["[int8, bool]", "True"]

#guard prints "def main():
    var o: Optional[DType] = None
    print(o == None)
    o = DType.int8
    print(o.value())
"
  ["True", "int8"]

#guard prints "def main() raises:
    var d = {DType.int8: 1}
    print(d[DType.int8])
"
  ["1"]

#guard prints "def main():
    print(repr([DType.int8]), repr(DType.bool), String(DType.int))
"
  ["Array[DType, 1]([DType.int8]) DType.bool int"]

#guard prints "def main():
    var d: DType = .int8
    print(d)
"
  ["int8"]

#guard prints "def main():
    var d = DType.int8
    print(d == .int8)
"
  ["True"]

#guard prints "def f[dt: DType = .int8](n: Int) -> Scalar[dt]:
    return Scalar[dt](n)
def main():
    print(f(300))
"
  ["44"]

#guard prints "def main():
    var d = DType.int8
    print(d in (DType.int8, DType.int16), d not in (DType.int8, DType.int16))
"
  ["True False"]

#guard prints "def main():
    for d in [DType.int8, DType.uint8, DType.float32, DType.bool, DType.int]:
        print(d, d.is_signed(), d.is_unsigned(), d.is_integral(), d.is_floating_point(), d.is_numeric())
"
  ["int8 True False True False True", "uint8 False True True False True", "float32 True False False True True", "bool False False False False False", "int True False True False True"]

-- What a `DType` does not have.
#guard rejected "def main():
    print(DType.int8 < DType.int16)
"
  "missingMethod" "main"

#guard rejected "def main():
    var x = DType()
"
  "noMatchingInit" "main"

#guard rejected "def main():
    print(Int(DType.int8))
"
  "noMatchingInit" "main"

#guard rejected "def main():
    print(DType(\"int8\"))
"
  "noMatchingInit" "main"

#guard rejected "def main():
    print(DType.int7)
"
  "unknownAttribute" "main"

#guard prints "def main():
    print(DType.mantissa_width[DType.float32](), DType.exponent_width[DType.float32](), DType.max_exponent[DType.float32](), DType.exponent_bias[DType.float32]())
"
  ["23 8 128 127"]

#guard prints "def main():
    print(DType._from_str(\"int8\").value())
"
  ["int8"]

#guard outside "def main():
    print(Scalar[DType.float8_e3m4](1))
"

-- In brackets it is known at compile time.
#guard rejected "def f(d: DType):
    var x = Scalar[d](3)
def main():
    f(DType.int8)
"
  "valueAsType" "f"

#guard prints "def f(n: Int) -> DType:
    if n == 1:
        return .int8
    return .float32
def main():
    var x: Scalar[f(1)] = 100
    print(x + x)
    var y: Scalar[f(2)] = 100
    print(y + y)
"
  ["-56", "200.0"]

#guard prints "def wide(d: DType) -> DType:
    if d == DType.int8:
        return DType.int16
    return DType.int64
def f[a: DType](x: Scalar[a]) -> Scalar[wide(a)]:
    return x.cast[wide(a)]() * x.cast[wide(a)]()
def main():
    print(f(Int8(100)), f(Int16(1000)))
"
  ["10000 1000000"]

#guard prints "def f[a: DType, wide: Bool]() -> Scalar[DType.float64 if wide else a]:
    return 1
def main():
    print(f[DType.int8, True](), f[DType.int8, False]())
"
  ["1.0 1"]

#guard prints "def main():
    comptime for dt in [DType.int8, DType.uint8, DType.float32]:
        print(Scalar[dt](200) + 100)
"
  ["44", "44", "300.0"]

#guard prints "def f[*dts: DType]():
    comptime for i in range(len(dts)):
        print(dts[i])
def main():
    f[DType.int8, .int16]()
"
  ["int8", "int16"]

#guard prints "def main():
    var x = Int8(3)
    print(x.dtype)
    var y: Scalar[x.dtype] = 4
    print(y)
"
  ["int8", "4"]

#guard prints "def name[dt: DType]() -> String:
    return String(dt).upper()
def main():
    print(name[DType.int8]())
"
  ["INT8"]

#guard rejected "def f[X: AnyType]() -> String:
    return \"?\"
def main():
    print(f[DType.int8]())
"
  "typeMismatch" "main"

-- Types compare as their `DType`s do.
#guard prints "def f[a: DType, b: DType]() -> Bool:
    return Scalar[a] == Scalar[b]
def main():
    print(f[DType.int8, DType.int8](), f[DType.int8, DType.int16]())
"
  ["True False"]

#guard prints "def f[dt: DType](x: Scalar[dt]):
    comptime if Scalar[dt] == Int:
        print(\"Int\")
    else:
        print(\"not\")
def main():
    f(3)
    f(Int8(3))
"
  ["Int", "not"]

#guard prints "def f[a: DType, b: DType]():
    print(a == b)
def main():
    f[DType.int8, DType.int8]()
    f[DType.int8, .int16]()
"
  ["True", "False"]

-- A `DType` hashes as the number that it keeps, a different one for each type.
#guard prints "def main():
    var codes: List[UInt8] = [1, 3, 4, 135, 134, 137, 136, 139, 138, 141, 140, 143, 142,
        145, 144, 82, 81, 79, 80, 75, 76, 77, 78, 64, 73]
    var types = [
        DType.bool, DType.int, DType.uint, DType.int8, DType.uint8, DType.int16,
        DType.uint16, DType.int32, DType.uint32, DType.int64, DType.uint64, DType.int128,
        DType.uint128, DType.int256, DType.uint256, DType.float64, DType.float32, DType.float16,
        DType.bfloat16, DType.float8_e4m3fn, DType.float8_e4m3fnuz, DType.float8_e5m2, DType.float8_e5m2fnuz, DType.float4_e2m1fn,
        DType.float8_e8m0fnu,
    ]
    for i in range(len(types)):
        if hash(types[i]) != hash(codes[i]):
            print(types[i])
    print(hash(DType.int8) == hash(UInt8(134)), len(types))
"
  ["False 25"]

-- The parts of a floating-point type, and the size of a type by its `DType`.
#guard prints "from std.sys import size_of
def main():
    print(DType.exponent_width[.float16](), DType.mantissa_width[.float16](), DType.max_exponent[.float16](),
        DType.exponent_bias[.float16](), size_of[DType.int16](), size_of[DType.float4_e2m1fn]())
"
  ["5 10 16 15 2 1"]

-- A number type that a condition chooses (`cd_*` of `tests/sweep/open-types/`).
#guard prints "struct Cell[W: Bool]:
    comptime K = DType.uint64 if Self.W else DType.uint32
    var a: Scalar[Self.K]

    def __init__(out self, a: Scalar[Self.K]):
        self.a = a

    def add(self, b: Scalar[Self.K]) -> Scalar[Self.K]:
        return self.a + b


def main():
    print(Cell[False](0xFFFF_FFFF).add(1), Cell[True](0xFFFF_FFFF).add(UInt64(1)))
"
  ["0 4294967296"]

#guard rejected "struct Cell[W: Bool]:
    comptime K = DType.uint64 if Self.W else DType.uint32
    var a: Scalar[Self.K]

    def __init__(out self, a: Scalar[Self.K]):
        self.a = a

    def add(self, b: Scalar[Self.K]) -> Scalar[Self.K]:
        return self.a + b


def main():
    print(Cell[True](5).add(UInt32(3)))
"
  "typeMismatch" "main"

#guard prints "def main():
    comptime K = DType.uint64 if 1 > 2 else DType.uint32
    var b: Scalar[K] = UInt32(6)
    print(b, K == DType.uint32)
"
  ["6 True"]

#guard rejected "def main():
    var b: Scalar[DType.uint99 if 1 > 2 else DType.uint32] = UInt32(6)
    print(b)
"
  "unknownAttribute" "main"

#guard rejected "def f[W: Bool](x: UInt32):
    comptime K = DType.uint64 if W else DType.uint32
    var y: Scalar[K] = x
    print(y)


def main():
    f[False](3)
"
  "typeMismatch" "f"

#guard prints "def f[W: Bool](x: UInt32):
    comptime K = DType.uint32 if W else DType.uint32
    var y: Scalar[K] = x
    print(y)


def main():
    f[False](3)
"
  ["3"]

end MojoGrimoireTest.Comptime.DTypeValues
