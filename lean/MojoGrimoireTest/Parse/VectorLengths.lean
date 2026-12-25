import MojoGrimoire.Driver.Main
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of numbers of lanes as values, and of vectors with twice or half as many
lanes (#1813). Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/vector-lengths/` records it.
-/

namespace MojoGrimoireTest.Parse.VectorLengths

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `source` prints when it finishes, or else the class of its
error. -/
private def result (source : String) : Except String (List String) :=
  match parseSubset source with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error _ => .error "not read"
  | .ok prog => match run prog 100000 with
    | .finished ls => .ok ls
    | .rejected r => .error (CheckError.className r.error)
    | _ => .error "not finished"

/-- Whether the function with the parameter `W: SIMDLength`, an `Int` $`k` of 3
and the body `body` gives `expected` for a `W` of 4. -/
private def gives (body : List String) (expected : Except String (List String)) : Bool :=
  let source := "\n".intercalate (["def f[W: SIMDLength]():", "    var k = 3"] ++ body.map ("    " ++ ·) ++
    ["", "", "def main():", "    f[4]()"])
  match result source, expected with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

/-! # Operators -/
#guard gives ["var n = W", "print(Int(n + 2), Int(n / 3), Int(n ** 2), n % 3, n << 2, n | 1, n > 2)"]
  (.ok ["6 1 16 1 16 5 True"])
#guard gives ["print(k + W, k % W, 9 << W, W * 1.5, repr(W + UInt8(1)))"] (.ok ["7 3 144 6.0 UInt8(5)"])
#guard gives ["var n = W - 11", "print(Int(n // 2), Int(n / 2), Int(-n))"] (.ok ["-4 -3 7"])
#guard gives ["var n = W", "n *= 5", "n >>= 1", "k += n", "var v = SIMD[DType.int16, 2](1, 2)", "v *= W", "print(k, v)"]
  (.ok ["13 [4, 8]"])
#guard gives ["var n = W", "print(Int(n % n))"] (.error "missingMethod")
#guard gives ["var n = W", "n += 1"] (.error "missingMethod")
#guard gives ["var n = W", "print(n is n)"] (.error "missingMethod")

/-! # Conversions -/
#guard gives ["var x: UInt8 = W", "var y: SIMD[DType.int32, 2] = W", "print(x, y, Bool(W))"] (.ok ["4 [4, 4] True"])
#guard gives ["var xs = [1, 2, 3, 4, 5]", "xs[W] = 9", "print(xs, max(k, W), 'ab' * W)"]
  (.ok ["[1, 2, 3, 4, 9] 4 abababab"])
#guard gives ["var n: SIMDLength = k", "n = k + 2", "print(Int(n))"] (.ok ["5"])
#guard gives ["var n: SIMDLength = UInt(3)"] (.error "typeMismatch")
#guard gives ["var o: Optional[Int] = W"] (.error "typeMismatch")
#guard gives ["print([3, W])"] (.ok ["[3, 4]"])
#guard gives ["var xs = [W, 3]", "print(Int(xs[0]), len(xs))"] (.ok ["4 2"])
#guard gives ["var xs = [W, k]"] (.error "typeMismatch")

/-! # What it is not -/
#guard gives ["print(W)"] (.error "notPrintable")
#guard gives ["print(String(W))"] (.error "noMatchingInit")
#guard gives ["if W:", "    print(1)"] (.error "missingMethod")
#guard gives ["ref r = W"] (.error "escapingReference")

/-- Whether the program of the function `f`, whose head is `head` and whose
body is `body`, and of a `main` that prints `call` gives `expected`. -/
private def resizes (head : String) (body : List String) (call : String) (expected : Except String (List String)) : Bool :=
  let source := "\n".intercalate (("def f" ++ head ++ ":") :: body.map ("    " ++ ·) ++
    ["", "", "def main():", "    print(" ++ call ++ ")"])
  match result source, expected with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

/-! # Twice and half as many lanes -/
#guard resizes "[W: Int](x: SIMD[DType.int32, W]) -> SIMD[DType.int32, W * 4]" ["return x.join(x).join(x.interleave(x))"]
  "f[2](SIMD[DType.int32, 2](1, 2))" (.ok ["[1, 2, 1, 2, 1, 1, 2, 2]"])
#guard resizes "[W: SIMDLength](x: SIMD[DType.int32, W]) -> SIMD[DType.int32, W // 2]" ["var a, b = x.split()", "return a + b"]
  "f[4](SIMD[DType.int32, 4](1, 2, 3, 4))" (.ok ["[4, 6]"])
#guard resizes "[W: Int](x: SIMD[DType.int32, W]) -> SIMD[DType.int32, W // 2]" ["var a, b = x.split()", "return a + b"]
  "f[4](SIMD[DType.int32, 4](1, 2, 3, 4))" (.error "typeMismatch")
#guard resizes "[W: SIMDLength](x: SIMD[DType.int32, W]) -> SIMD[DType.int32, W // 2]" ["return x.deinterleave()[1]"]
  "f[4](SIMD[DType.int32, 4](1, 2, 3, 4))" (.error "typeMismatch")
#guard resizes "[W: SIMDLength](x: SIMD[DType.int32, W]) -> SIMD[DType.int32, W]" ["return x.join(x).split()[0]"]
  "f[4](SIMD[DType.int32, 4](1, 2, 3, 4))" (.error "typeMismatch")
#guard resizes "[W: SIMDLength](x: SIMD[DType.int32, W]) -> Int32"
  ["comptime if W == 1:", "    return x[0]", "else:", "    var a, b = x.split()", "    return f(a) + f(b)"]
  "f(SIMD[DType.int32, 4](1, 2, 3, 4))" (.ok ["10"])

/-! # A quotient in the type of a parameter -/
#guard resizes "[W: SIMDLength](y: SIMD[DType.int32, W // 2]) -> Int32" ["return y[0]"]
  "f[4](SIMD[DType.int32, 2](5, 6))" (.ok ["5"])
#guard resizes "[W: Int](y: SIMD[DType.int32, W // 2]) -> Int32" ["return y[0]"]
  "f[4](SIMD[DType.int32, 2](5, 6))" (.error "typeMismatch")

/-! # A number of lanes as an index -/
#guard resizes "[T: Indexer](x: T) -> Int" ["return index(x)"]
  "conforms_to(SIMDLength, Indexer), f(SIMDLength(2)), index(SIMD[DType.int32, 2](1, 2).length)" (.ok ["True 2 2"])

end MojoGrimoireTest.Parse.VectorLengths
