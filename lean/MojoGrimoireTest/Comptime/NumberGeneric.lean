import MojoGrimoire.Driver.Main

/-!
Tests of functions and structs with a parameter `dt: DType` (#2052), from the
probes of `tests/sweep/number-generic/`. Each verdict is the pinned
compiler's.
-/

namespace MojoGrimoireTest.Comptime.NumberGeneric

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

-- Bodies: each call runs the function for its type.
#guard prints "def f[dt: DType](x: Scalar[dt]) -> Scalar[dt]:
    return x * 2
def main():
    print(f(Int8(100)), f(Float32(1.5)), f(UInt16(3)), f(3), f(2.5))
"
  ["-56 3.0 6 6 5.0"]

#guard prints "def f[dt: DType](x: Scalar[dt]) -> Scalar[dt]:
    return abs(x)
def main():
    print(f(Int8(-12)), f(-1.5))
"
  ["12 1.5"]

#guard prints "def f[dt: DType](x: Scalar[dt], y: Scalar[dt]):
    print(min(x, y), max(x, y))
def main():
    f(Int8(-12), 3)
    f(-1.5, 2.0)
"
  ["-12 3", "-1.5 2.0"]

#guard prints "def f[dt: DType](x: Scalar[dt]) -> Scalar[dt]:
    return x ** 2
def main():
    print(f(Int8(12)), f(1.5))
"
  ["-112 2.25"]

#guard prints "def f[dt: DType](x: Scalar[dt], y: Scalar[dt]):
    var t = divmod(x, y)
    print(t[0], t[1])
def main():
    f(Int8(-7), 2)
"
  ["-4 1"]

#guard prints "def f[dt: DType](x: Scalar[dt]) -> Scalar[dt]:
    return round(x)
def main():
    print(f(4.5), f(4))
"
  ["4.0 4"]

#guard prints "def f[dt: DType](x: Scalar[dt]) -> Scalar[dt]:
    if x <= 1:
        return 1
    return x * f(x - 1)
def main():
    print(f(Int8(5)), f(5), f(5.0), f(UInt8(6)))
"
  ["120 120 120.0 208"]

#guard prints "def f[dt: DType](x: Scalar[dt]):
    print(x)
    print(\"x is\", x, \"of\", dt)
def main():
    f(Int8(3))
    f(3.0)
    f(Scalar[DType.bool](True))
"
  ["3", "x is 3 of int8", "3.0", "x is 3.0 of float64", "True", "x is True of bool"]

#guard prints "def f[dt: DType](x: Scalar[dt]) -> String:
    return String(x) + \"!\"
def main():
    print(f(Int8(3)), f(1e30))
"
  ["3! 1e+30!"]

-- Literals become numbers of the type, and nothing else does.
#guard prints "def f[dt: DType]() -> Scalar[dt]:
    return 1 << 70 >> 68
def main():
    print(f[DType.uint8]())
"
  ["4"]

#guard prints "def f[dt: DType](x: Scalar[dt]) -> Bool:
    return x == 300
def main():
    print(f(Int8(44)), f(300))
"
  ["True True"]

#guard prints "def f[dt: DType]() -> Scalar[dt]:
    comptime k: Scalar[dt] = 7
    return k * k
def main():
    print(f[DType.int8](), f[DType.uint8](), f[DType.float32]())
"
  ["49 49 49.0"]

#guard prints "def f[dt: DType](x: Scalar[dt]) -> Scalar[dt]:
    return x if x > 0.5 else 1.5
def main():
    print(f(2.5), f(0.1))
"
  ["2.5 1.5"]

#guard rejected "def f[dt: DType]() -> Scalar[dt]:
    return Scalar[dt](3.5)
def main():
    print(f[DType.float32](), f[DType.int8]())
"
  "violatedConstraint" "f__v2"

#guard rejected "def f[dt: DType](x: Scalar[dt]) -> Scalar[dt]:
    var k = 2
    return x * k
def main():
    print(f(Int8(1)))
"
  "typeMismatch" "f"

#guard rejected "def f[dt: DType](x: Scalar[dt], n: Int) -> Scalar[dt]:
    return x + n
def main():
    print(f(Int8(1), 2))
"
  "typeMismatch" "f"

#guard rejected "def f[dt: DType](x: Scalar[dt]) -> Int8:
    return x
def main():
    print(f(Int8(3)))
"
  "typeMismatch" "f"

#guard rejected "def f[dt: DType](x: Scalar[dt]):
    comptime if dt == DType.int8:
        var y: Int8 = x
        print(y)
def main():
    f(Int8(3))
"
  "typeMismatch" "f"

-- Conversions.
#guard prints "def f[dt: DType](n: Int) -> Scalar[dt]:
    return Scalar[dt](n)
def main():
    print(f[DType.int8](300), f[DType.float32](3), f[DType.bool](3))
"
  ["44 3.0 True"]

#guard prints "def f[dt: DType](x: Scalar[dt]) -> Int:
    return Int(x)
def main():
    print(f(Float32(3.7)), f(UInt8(200)), f(Int8(-3)))
"
  ["3 200 -3"]

#guard prints "def f[a: DType, b: DType](x: Scalar[a]) -> Scalar[b]:
    return x.cast[b]()
def main():
    print(f[DType.int16, DType.int8](300))
    print(f[b=DType.int8](Int16(300)))
"
  ["44", "44"]

#guard prints "def f[a: DType, b: DType](x: Scalar[a]) -> Scalar[b]:
    return Scalar[b](x)
def main():
    print(f[b=DType.uint8](Int16(-1)))
"
  ["255"]

#guard prints "def f[dt: DType](x: Scalar[dt]):
    comptime if dt == DType.int8:
        var y = rebind[Int8](x)
        print(y)
def main():
    f(Int8(3))
    f(3)
"
  ["3"]

#guard rejected "def f[dt: DType](x: Scalar[dt]):
    var y = rebind[Int8](x)
    print(y)
def main():
    f(Int8(3))
    f(3)
"
  "typeMismatch" "f__v2"

#guard rejected "def f[dt: DType](n: Bool) -> Scalar[dt]:
    return Scalar[dt](n)
def main():
    print(f[DType.int8](True), f[DType.float32](True))
"
  "violatedConstraint" "f__v2"

-- What only some types can do.
#guard rejected "def f[dt: DType](x: Scalar[dt], y: Scalar[dt]) -> Scalar[dt]:
    return x & y
def main():
    print(f(1.5, 2.5))
"
  "violatedConstraint" "f__v1"

#guard prints "def f[dt: DType](x: Scalar[dt], y: Scalar[dt]) -> Scalar[dt]:
    return x & y
def main():
    pass
"
  []

#guard prints "def f[dt: DType](x: Scalar[dt], y: Scalar[dt]) -> Scalar[dt] where dt.is_integral():
    return x & y
def main():
    print(f(Int8(7), Int8(2)))
"
  ["2"]

#guard rejected "def f[dt: DType](x: Scalar[dt], y: Scalar[dt]) -> Scalar[dt] where dt.is_integral():
    return x & y
def main():
    print(f(1.5, 2.5))
"
  "violatedConstraint" "main"

#guard rejected "def f[dt: DType](n: Scalar[dt]):
    for i in range(n):
        print(i)
def main():
    f(2.5)
"
  "violatedConstraint" "f__v1"

#guard prints "def f[dt: DType](a: Scalar[dt], n: Scalar[dt], s: Scalar[dt]):
    for i in range(a, n, s):
        print(i)
def main():
    f(UInt8(2), UInt8(9), UInt8(3))
"
  ["2", "5", "8"]

#guard prints "def g[dt: DType](x: Scalar[dt]) where dt.is_integral() or dt.is_floating_point():
    print(\"num\")
def main():
    g(Int8(3))
    g(1.5)
"
  ["num", "num"]

#guard prints "from std.math import sqrt
def f[dt: DType](x: Scalar[dt]) -> Scalar[dt]:
    return sqrt(x)
def main():
    print(f(4.0), f(Float32(2)))
"
  ["2.0 1.4142135"]

-- Numbers of such a type inside other values.
#guard prints "def f[dt: DType, n: Int](xs: Array[Scalar[dt], n]) -> Scalar[dt]:
    var s = Scalar[dt](0)
    for i in range(n):
        s += xs[i]
    return s
def main():
    var a: Array[Float32, 3] = [1, 2, 3]
    print(f(a))
"
  ["6.0"]

#guard prints "struct Acc[dt: DType]:
    var xs: List[Scalar[Self.dt]]
    def __init__(out self):
        self.xs = []
    def add(mut self, x: Scalar[Self.dt]):
        self.xs.append(x)
    def total(self) -> Scalar[Self.dt]:
        var s = Scalar[Self.dt](0)
        for x in self.xs:
            s += x
        return s
def main():
    var a = Acc[DType.int8]()
    a.add(100)
    a.add(100)
    print(a.total())
"
  ["-56"]

#guard prints "def g[X: Copyable & Deinitable](xs: List[X]) -> Int:
    return len(xs)
def f[dt: DType](xs: List[Scalar[dt]]) -> Int:
    return g(xs)
def main():
    var l: List[Int8] = [1, 2]
    print(f(l))
"
  ["2"]

#guard prints "def f[dt: DType, k: Scalar[dt]](x: Scalar[dt]) -> Scalar[dt]:
    return x + k
def main():
    print(f[DType.int8, 100](100))
    print(f[DType.int8, 100](Int8(100)))
"
  ["-56", "-56"]

#guard prints "def f[dt: DType](x: Scalar[dt], xs: List[Int]) -> Int:
    return xs[x]
def main():
    print(f(Int8(1), [4, 5]))
"
  ["5"]

-- Calls.
#guard rejected "def f[dt: DType](x: Scalar[dt], y: Scalar[dt]) -> Scalar[dt]:
    return x + y
def main():
    print(f(Int8(100), Int16(100)))
"
  "typeMismatch" "main"

#guard rejected "def f[dt: DType]() -> Scalar[dt]:
    return 3
def main():
    var x: Int8 = f()
    print(x)
"
  "arityMismatch" "main"

#guard prints "def f[dt: DType](x: Scalar[dt]) -> Scalar[dt]:
    return x + 1
def main():
    print(f[DType.int8](127))
    print(f[.uint8](255))
    print(f[DType.float32](1))
"
  ["-128", "0", "2.0"]

#guard prints "def f[dt: DType](x: Scalar[dt]) where dt.is_integral():
    print(\"int\")
def f[dt: DType](x: Scalar[dt]) where dt.is_floating_point():
    print(\"float\")
def main():
    f(Int8(3))
    f(3.5)
"
  ["int", "float"]

-- Vectors.
#guard rejected "def f[dt: DType, n: Int](x: SIMD[dt, n]) -> Scalar[dt]:
    var s = Scalar[dt](0)
    for i in range(n):
        s += x[i]
    return s
def main():
    print(f(SIMD[DType.int8, 4](1, 2, 3, 4)))
"
  "typeMismatch" "main"

#guard prints "def f[dt: DType, n: SIMDLength](x: SIMD[dt, n], y: SIMD[dt, n]) -> SIMD[DType.bool, n]:
    return x.lt(y)
def main():
    print(f(SIMD[DType.float32, 2](1, 5), 3))
"
  ["[True, False]"]

#guard prints "def f[dt: DType, n: SIMDLength](x: SIMD[dt, n]) -> Scalar[dt]:
    var s = Scalar[dt](0)
    for i in range(n):
        s += x[i]
    return s
def main():
    print(f(SIMD[DType.int8, 4](1, 2, 3, 4)), f(Int8(3)))
"
  ["10 3"]

#guard prints "def f[dt: DType, n: Int](x: Scalar[dt]) -> SIMD[dt, n]:
    return SIMD[dt, n](x)
def main():
    print(f[n=4](Int8(3)))
"
  ["[3, 3, 3, 3]"]

#guard rejected "def f[n: Int](x: SIMD[DType.int8, n]):
    print(n)
def main():
    f(SIMD[DType.int8, 4](1))
"
  "typeMismatch" "main"

#guard prints "@fieldwise_init
struct W4[dt: DType](Copyable, Writable):
    var v: SIMD[Self.dt, 4]
    def total(self) -> Scalar[Self.dt]:
        return self.v.reduce_add()
def main():
    var w = W4[DType.float32](SIMD[DType.float32, 4](1, 2, 3, 4))
    print(w.total(), w)
"
  ["10.0 W4[DType.float32](v=[1.0, 2.0, 3.0, 4.0])"]

-- Structs.
#guard prints "@fieldwise_init
struct V2[dt: DType](Copyable):
    var x: Scalar[Self.dt]
    var y: Scalar[Self.dt]
    def dot(self, o: Self) -> Scalar[Self.dt]:
        return self.x * o.x + self.y * o.y
def main():
    var a = V2[DType.float32](1, 2)
    print(a.dot(a))
    var b = V2[DType.int8](100, 2)
    print(b.dot(b))
"
  ["5.0", "20"]

#guard prints "@fieldwise_init
struct V2[dt: DType](Copyable):
    var x: Scalar[Self.dt]
    var y: Scalar[Self.dt]
def main():
    var a = V2(Float32(1), Float32(2))
    print(a.x, a.dt)
    var b = V2(1.5, 2)
    print(b.x, b.y, b.dt)
"
  ["1.0 float32", "1.5 2.0 float64"]

#guard prints "@fieldwise_init
struct V2[dt: DType](Copyable, Writable):
    var x: Scalar[Self.dt]
def main():
    print(V2(Float32(1)))
"
  ["V2[DType.float32](x=1.0)"]

end MojoGrimoireTest.Comptime.NumberGeneric
