import MojoGrimoire.Driver.Main

/-!
Tests of vectors whose lanes compile-time code counts (#1813), from the probes
of `tests/sweep/simd/width_*.cases.json`. Each verdict is the pinned
compiler's.
-/

namespace MojoGrimoireTest.Comptime.Lanes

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

-- Vector types with a computed number of lanes.
#guard prints "comptime n = 4
comptime D = DType.int32
def main():
    var v: SIMD[D, n] = 1
    print(v, SIMD[DType.int32, n * 2](1), SIMD[D, 2 + 2](1))
    comptime m = 2
    print(SIMD[D, m](3))
"
  ["[1, 1, 1, 1] [1, 1, 1, 1, 1, 1, 1, 1] [1, 1, 1, 1]", "[3, 3]"]

#guard prints "def main():
    comptime n = 2
    var v: SIMD[DType.int8, n * 2] = 3
    print(v)
    comptime for i in range(1, 3):
        print(SIMD[DType.int8, 2 ** i](1))
"
  ["[3, 3, 3, 3]", "[1, 1]", "[1, 1, 1, 1]"]

#guard prints "comptime n = 2
def main():
    print(SIMD[length=n, dtype=DType.int8](1), SIMD[dtype=DType.int8, length=n](1))
"
  ["[1, 1] [1, 1]"]

#guard prints "def f[W: Int](x: UInt8) -> SIMD[DType.uint8, W]:
    return SIMD[DType.uint8, W](x)
def main():
    print(f[4](7), f[1](7))
"
  ["[7, 7, 7, 7] 7"]

#guard prints "def f[W: Int](x: SIMD[DType.uint8, W * 2]) -> Int:
    return Int(x.reduce_add())
def main():
    print(f[2](SIMD[DType.uint8, 4](2)))
"
  ["8"]

#guard prints "struct S[W: Int](Copyable, Movable):
    var v: SIMD[DType.uint8, Self.W]
    def __init__(out self, x: UInt8):
        self.v = SIMD[DType.uint8, Self.W](x)
    def sum(self) -> Int:
        return Int(self.v.reduce_add())
def main():
    var s = S[8](2)
    print(s.sum(), s.v)
"
  ["16 [2, 2, 2, 2, 2, 2, 2, 2]"]

#guard prints "def f[W: Int](x: SIMD[DType.int32, W]) -> Int32:
    var s: Int32 = 0
    for i in range(W):
        s += x[i]
    return s
def main():
    print(f[4](SIMD[DType.int32, 4](1,2,3,4)))
"
  ["10"]

#guard prints "def f[W: Int](x: SIMD[DType.uint8, W], y: UInt8) -> Int:
    var m = x.eq(SIMD[DType.uint8, W](y))
    if m.reduce_or():
        return 1
    return 0
def main():
    print(f[4](SIMD[DType.uint8, 4](1,2,3,4), 3), f[4](SIMD[DType.uint8, 4](1,2,3,4), 9))
"
  ["1 0"]

#guard prints "def f[W: Int](x: UInt8) -> Int:
    var v = SIMD[DType.uint8, W](x, x)
    return 1
def main():
    print(1)
"
  ["1"]

#guard prints "def main():
    comptime k = 2
    var x = SIMD[DType.uint8, 4](1,2,3,4)
    print(x.slice[k](), x.slice[k, offset=k](), x.rotate_left[k - 1](), x.shift_right[k]())
"
  ["[1, 2] [3, 4] [2, 3, 4, 1] [0, 0, 1, 2]"]

#guard prints "def f[W: Int, K: Int](x: SIMD[DType.uint8, W]) -> SIMD[DType.uint8, K]:
    return x.slice[K]()
def main():
    print(f[4, 2](SIMD[DType.uint8, 4](1,2,3,4)))
"
  ["[1, 2]"]

#guard prints "def f[W: Int](xs: List[SIMD[DType.int8, W]]) -> Int:
    return len(xs)
def main():
    print(f[2]([SIMD[DType.int8, 2](1)]))
"
  ["1"]

-- A `DType` in brackets.
#guard prints "def f[t: DType](x: Int) -> Int:
    comptime if t == .uint32:
        return x
    return 0
def main():
    print(f[.uint32](3), f[DType.int8](3))
"
  ["3 0"]

#guard prints "from std.memory import bitcast
def main():
    print(bitcast[.uint32, 1](Float32(1.0)), bitcast[.uint8, 4](UInt32(258)))
"
  ["1065353216 [2, 1, 0, 0]"]

#guard prints "from std.memory import pack_bits
def f[W: Int](x: SIMD[DType.uint8, W]) -> UInt32:
    return UInt32(pack_bits[.uint16](x.eq(SIMD[DType.uint8, W](3))))
def main():
    print(f[16](SIMD[DType.uint8, 16](3)))
"
  ["65535"]

-- What an argument tells.
#guard prints "def f[W: SIMDLength](x: SIMD[DType.uint8, W]) -> Int:
    return Int(x.reduce_add())
def main():
    print(f(SIMD[DType.uint8, 4](2)), f(UInt8(3)), f[2](SIMD[DType.uint8, 2](1,5)))
"
  ["8 3 6"]

#guard prints "def f[W: SIMDLength](x: SIMD[DType.uint8, W], y: SIMD[DType.uint8, W]) -> UInt8:
    return (x + y).reduce_add()
def main():
    print(f(SIMD[DType.uint8, 4](2), 1))
"
  ["12"]

#guard prints "def f[W: SIMDLength](x: SIMD[DType.int, W]) -> Int:
    return Int(x.reduce_add())
def main():
    print(f(3), f(4 + 5))
"
  ["3 9"]

#guard prints "def f[W: Int](y: Array[Int, W], x: SIMD[DType.uint8, W]) -> UInt8:
    return x.reduce_add()
def main():
    print(f([1,2,3,4], SIMD[DType.uint8, 4](2)))
"
  ["8"]

#guard prints "def f[W: Int](y: Array[Int, W], x: SIMD[DType.uint8, W * 2]) -> UInt8:
    return x.reduce_add()
def main():
    print(f([1,2], SIMD[DType.uint8, 4](2)))
"
  ["8"]

#guard rejected "def f[W: SIMDLength](x: UInt8) -> SIMD[DType.uint8, W]:
    return x
def main():
    var v: SIMD[DType.uint8, 2] = f(3)
    print(v)
"
  "arityMismatch" "main"

#guard rejected "def f[W: Int](x: SIMD[DType.uint8, W]) -> Int:
    return Int(x.reduce_add())
def main():
    print(f(SIMD[DType.uint8, 4](2)))
"
  "typeMismatch" "main"

#guard rejected "def f[W: Int](x: SIMD[DType.uint8, W], y: Array[Int, W]) -> UInt8:
    return x.reduce_add()
def main():
    print(f(SIMD[DType.uint8, 4](2), [1,2,3,4]))
"
  "typeMismatch" "main"

#guard rejected "def f[W: SIMDLength](x: SIMD[DType.float64, W]) -> Int:
    return Int(W)
def main():
    print(f(3), f(2.5))
"
  "typeMismatch" "main"

#guard rejected "def f[W: Int](x: SIMD[DType.uint8, W * 2], y: Array[Int, W]) -> UInt8:
    return x.reduce_add()
def main():
    print(f(SIMD[DType.uint8, 4](2), [1,2]))
"
  "typeMismatch" "main"

-- The number of lanes as an `Int`.
#guard prints "def f[W: SIMDLength]() -> Int:
    comptime if W == 4:
        return 1
    elif W > 4:
        return 2
    return 3
def main():
    print(f[4](), f[8](), f[2]())
"
  ["1 2 3"]

#guard prints "def f[W: SIMDLength]() -> Int:
    var n: Int = W
    return n + 1
def main():
    print(f[4]())
"
  ["5"]

#guard prints "def f[W: SIMDLength]() -> Int:
    return W
def main():
    print(f[4]())
"
  ["4"]

#guard prints "def g[N: Int]() -> Int:
    return N
def f[W: SIMDLength]() -> Int:
    return g[W]()
def main():
    print(f[4]())
"
  ["4"]

#guard prints "def g[N: SIMDLength]() -> Int:
    return Int(N)
def f[W: Int]() -> Int:
    return g[W]()
def main():
    print(f[4]())
"
  ["4"]

#guard prints "def f[W: SIMDLength]():
    var k = 3
    print(1 + W)
def main():
    f[4]()
"
  ["5"]

#guard prints "def f[W: SIMDLength]():
    var k = 3
    print(W << 1)
def main():
    f[4]()
"
  ["8"]

#guard prints "def f[W: SIMDLength]():
    var k = 3
    var xs = [1,2,3,4,5]
    print(xs[W])
def main():
    f[4]()
"
  ["5"]

#guard prints "def f[W: SIMDLength]():
    var k = 3
    var i = 0
    while i < W:
        i += 1
    print(i)
def main():
    f[4]()
"
  ["4"]

-- Errors.
#guard rejected "def f[W: Int](x: SIMD[DType.uint8, W]) -> Int:
    return 1
def main():
    print(f[2](SIMD[DType.uint8, 4](2)))
"
  "typeMismatch" "main"

#guard rejected "def f[W: Int](x: SIMD[DType.uint8, W]) -> SIMD[DType.uint8, 4]:
    return x
def main():
    print(f[4](SIMD[DType.uint8, 4](1,2,3,4)))
"
  "typeMismatch" "f"

#guard rejected "def f[W: Int](x: SIMD[DType.uint8, W]) -> UInt8:
    return x
def main():
    print(f[1](5))
"
  "typeMismatch" "f"

#guard rejected "def f[W: Int](x: UInt8) -> Int:
    var v = SIMD[DType.uint8, W](x)
    return v
def main():
    print(1)
"
  "typeMismatch" "f"

#guard rejected "def f[W: Int](x: UInt8) -> Int:
    var v = SIMD[DType.uint8, W](x)
    return Int(v.reduce_add())
def main():
    print(f[3](7))
"
  "violatedConstraint" "f__v1"

#guard rejected "def f[W: Int](x: SIMD[DType.uint8, W]) -> Int:
    return Int(x)
def main():
    print(f[2](7))
"
  "violatedConstraint" "f__v1"

#guard rejected "def f[W: Int]() -> SIMD[DType.uint8, W]:
    return [1, 2]
def main():
    print(f[4]())
"
  "noMatchingInit" "f__v1"

#guard rejected "def f[t: Int](x: Int) -> Int:
    return x
def main():
    print(f[.uint32](3))
"
  "unknownAttribute" "main"

#guard rejected "comptime n = True
def main():
    print(SIMD[DType.int8, n](1))
"
  "typeMismatch" "main"

#guard rejected "comptime n = 2.0
def main():
    print(SIMD[DType.int8, n](1))
"
  "typeMismatch" "main"

#guard rejected "def main():
    print(Scalar[DType.int8, 2](1))
"
  "arityMismatch" "main"

#guard rejected "def main():
    print(SIMD[DType.int8, zz](1))
"
  "unknownVariable" "main"

-- Lanes of a type that is a parameter, and a `DType` as a value.
#guard prints "def f[t: DType, W: Int](x: Scalar[t]) -> SIMD[t, W]:
    var v = SIMD[t, W](x)
    v += 1
    return v
def main():
    print(f[DType.int32, 4](7), f[.uint8, 2](7))
"
  ["[8, 8, 8, 8] [8, 8]"]

#guard prints "def f(t: DType):
    print(t)
def main():
    f(.uint32)
    var d: DType = .int8
    print(d)
"
  ["uint32", "int8"]

-- A `SIMDLength` is a value, but has no text, and vectors of unknown lengths join.
#guard rejected "def f[W: SIMDLength]():
    var k = 3
    print(W + 1)
def main():
    f[4]()
" "notPrintable" "f"

#guard prints "def f[W: SIMDLength]():
    var k = 3
    var n = W
    print(Int(n))
def main():
    f[4]()
" ["4"]

#guard prints "def f[W: SIMDLength](x: SIMD[DType.int32, W]) -> SIMD[DType.int32, W * 4]:
    return x.join(x).join(x.join(x))
def main():
    print(f(SIMD[DType.int32, 2](1,2)))
" ["[1, 2, 1, 2, 1, 2, 1, 2]"]

-- Two vectors with an unknown number of lanes join to one with twice as many.
#guard prints "def wide[W: SIMDLength, //](a: SIMD[DType.int32, W], b: SIMD[DType.int32, W]) -> SIMD[DType.int32, 2 * W]:
    return a.join(b)


def wide2[W: SIMDLength, //](a: SIMD[DType.int32, W], b: SIMD[DType.int32, W]) -> SIMD[DType.int32, W * 2]:
    var x: SIMD[DType.int32, 2 * W] = a.interleave(b)
    return x



def main():
    var a = SIMD[DType.int32, 4](1, 2, 3, 4)
    print(wide(a, a * 10), wide2(a, a))
"
  ["[1, 2, 3, 4, 10, 20, 30, 40] [1, 1, 2, 2, 3, 3, 4, 4]"]
#guard rejected "def wide[W: SIMDLength, //](a: SIMD[DType.int32, W], b: SIMD[DType.int32, W]) -> SIMD[DType.int32, W]:
    return a.join(b)


def main():
    var a = SIMD[DType.int32, 4](1, 2, 3, 4)
    print(wide(a, a * 10))
" "typeMismatch" "wide"

-- A vector in memory with a number of lanes that is a parameter.
#guard prints "def get[W: Int](p: Pointer[Int32, _]) -> SIMD[DType.int32, W]:
    return p.unsafe_load[width=W]()


def put[W: SIMDLength, //](p: MutPointer[Int32, _], x: SIMD[DType.int32, W]):
    p.unsafe_store(1, x)
    p.unsafe_store[width=W](x + 1)


def main():
    var xs: List[Int32] = [1, 2, 3, 4]
    print(get[4](xs.unsafe_ptr()), get[1](xs.unsafe_ptr()))
    put(xs.unsafe_ptr(), SIMD[DType.int32, 2](8, 9))
    print(xs)
"
  ["[1, 2, 3, 4] 1", "[9, 10, 9, 4]"]

#guard prints "def f[W: SIMDLength](x: SIMD[DType.int32, W]) -> SIMD[DType.int32, W * 2]:
    return x.join(x)
def main():
    print(f(SIMD[DType.int32, 2](1,2)))
" ["[1, 2, 1, 2]"]

end MojoGrimoireTest.Comptime.Lanes
