import MojoGrimoire.Driver.Main
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of lists made of a literal, the index of a number, names of types that a
variable hides, results given in an `out` parameter and `Scalar(x)` (#1331, #1598,
#1813), and of a loop that never runs (#346). Each expected outcome is the
compiler's, as `tests/sweep/literal-types/`, `integers/`, `vector-inits/` and
`constant-tests/` record it.
-/

namespace MojoGrimoireTest.Parse.LiteralCases

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp MojoGrimoire.Driver

/-- What the program `src` prints, or the class of its error. -/
private def result (src : String) : Except String (List String) :=
  match parseSubset src with
  | .error (.rejected r) => .error (CheckError.className r.error)
  | .error _ => .error "not read"
  | .ok prog => match run prog 100000 with
    | .finished out => .ok out
    | .rejected r => .error (CheckError.className r.error)
    | _ => .error "not finished"

/-- `result` of a `main` whose body is `body`, after the text `before`. -/
private def body (body : List String) (before : String := "") : Except String (List String) :=
  result (before ++ "\n".intercalate ("def main():" :: body.map ("    " ++ ·)) ++ "\n")

/-- Whether `r` printed the lines `out`. -/
private def prints (r : Except String (List String)) (out : List String) : Bool :=
  match r with | .ok o => o == out | .error _ => false

/-- Whether `r` is an error of the class `c`. -/
private def fails (r : Except String (List String)) (c : String) : Bool :=
  match r with | .error e => e == c | .ok _ => false

/-! # A list made of a literal -/
#guard prints (body ["print(List[Float64]([1.5, 2]), List[Int]([1, 2]))"]) ["[1.5, 2.0] [1, 2]"]
#guard prints (body ["var ys: List[Int] = [1]", "print(List([ys.copy(), [3]]))"]) ["[[1], [3]]"]
#guard fails (body ["print(List[Float64]([1, 2.5]))"]) "noMatchingInit"
#guard fails (body ["print(List[Int8]([1, Int8(2)]))"]) "noMatchingInit"
#guard fails (body ["print(List[List[Int]]([List[Int](), [2.5]]))"]) "violatedConstraint"

/-! # Numbers from list literals -/
#guard prints (body ["var x = 1.5", "print(Int([1]), Bool([[2]]), Float32([True]), Float32([x]), Float64([2.5]))"])
  ["1 True 1.0 1.5 2.5"]
#guard fails (body ["print(Bool([1.5, 2]))"]) "violatedConstraint"
#guard fails (body ["print(Bool([1, 2]))"]) "noMatchingInit"
#guard fails (body ["print(Int([]))"]) "noMatchingInit"
#guard fails (body ["var n = 1", "print(Bool([n]))"]) "noMatchingInit"
#guard fails (body ["var b: Bool = [1.5]"]) "noMatchingInit"
#guard fails (body ["var b = True", "print(b == [1.5, 2])"]) "noMatchingInit"
#guard fails (body ["var b = True", "print(b == [1.5, True])"]) "typeMismatch"

/-! # The index of a number -/
#guard prints (body ["var x = 7", "x[0] = 8", "print(x[0])"]) ["8"]
#guard fails (body ["var x = 7", "var i: Int64 = 0", "print(x[i])"]) "typeMismatch"
#guard fails (body ["var x = 7", "var i: UInt8 = 0", "x[i] = 1"]) "typeMismatch"

/-! # Hidden names -/
#guard fails (body ["var Byte = 5", "var x: Byte = 3", "print(x)"]) "valueAsType"
#guard prints (body ["var x: Byte = 3", "var Byte = 5", "print(x, Byte)"]) ["3 5"]
#guard prints (body ["var Byte = 5", "var x: UInt8 = 3", "print(x, Byte)"]) ["3 5"]
#guard fails (body ["var StringSlice = 5", "var x: StringSlice = \"a\"", "print(x)"]) "valueAsType"

/-! # Results in an `out` parameter -/
/-- A struct with a test that gives its result, of the type `t`, in a parameter. -/
private def tested (t : String) (value : String := "self.n > 0") : String :=
  "@fieldwise_init\nstruct S(Boolable):\n    var n: Int\n\n    def __bool__(self, out r: " ++ t ++
    "):\n        r = " ++ value ++ "\n\n\n"
#guard prints (body ["var s = S(3)", "print(Bool(s), not s)"] (tested "Bool")) ["True False"]
#guard fails (body ["print(Bool(S(1)))"] (tested "Int" "self.n")) "traitConformance"

/-! # `Scalar(x)` -/
#guard prints (body ["var n = 3", "print(Scalar(n) + 1, Scalar(2.5), Scalar(True), Scalar(UInt8(3)))"]) ["4 2.5 True 3"]
#guard fails (body ["print(Scalar())"]) "noMatchingInit"
#guard fails (body ["print(Scalar(\"a\"))"]) "ambiguousCall"

/-! # A loop that never runs -/
/-- A struct whose value says when it dies. -/
private def noisy : String :=
  "struct T:\n    var n: Int\n\n    def __init__(out self, n: Int):\n        self.n = n\n\n" ++
    "    def __deinit__(deinit self):\n        print(\"del\", self.n)\n\n\n"
#guard prints (body ["var a = T(1)", "print(\"before\")", "while False:", "    print(a.n)", "print(\"after\")"] noisy)
  ["del 1", "before", "after"]

end MojoGrimoireTest.Parse.LiteralCases
