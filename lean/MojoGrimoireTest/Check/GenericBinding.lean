import MojoGrimoire.Driver.Main
import MojoGrimoire.Parse.Subset

/-!
Tests of the type parameters of a generic function inside the types of its
parameters (#1333, `Check.bindTypes`): what a list, an array, a tuple, an
optional value and a function give, the instances at types of lists, and the
errors. The programs `in_*` of `tests/sweep/traits` hold the compiler's
results.
-/

namespace MojoGrimoireTest.Check.GenericBinding

open MojoGrimoire MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of the program with the functions `defs` and a `main` whose
body is `body`; none for a syntax error. -/
private def result (defs body : List String) : Option Outcome :=
  match parse ("\n".intercalate (defs ++ "def main():" :: body.map ("    " ++ ·))) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- Whether the program prints `out`. -/
private def prints (defs body out : List String) : Bool :=
  result defs body == some (.finished out)

/-- Whether the program is rejected with an error of the class `c`. -/
private def rejects (defs body : List String) (c : String) : Bool :=
  match result defs body with
  | some (.rejected r) => Driver.CheckError.className r.error == c
  | _ => false

/-- The type that the type argument `a` denotes in a program without structs. -/
private def typeArg (a : String) : Option (Except CheckError Ty) :=
  (parse "def main():\n    pass\n").toOption.map (typeArgTy · a)

private def size : List String := ["def f[T: Copyable](xs: List[T]) -> Int:", "    return len(xs)"]
private def same : List String := ["def g[T: Copyable](x: T) -> T:", "    return x.copy()"]
private def ints : String := "var xs: List[Int] = [1, 2]"

-- A list gives the type of its elements, at any depth.
#guard prints size [ints, "print(f(xs))"] ["2"]
#guard prints ["def f[T: Copyable](xs: List[List[T]]) -> T:", "    return xs[0][0].copy()"]
  ["var xs: List[List[Int]] = [[7]]", "print(f(xs))"] ["7"]

-- So do an array, a tuple, an optional value, a plain value for one, and a function.
#guard prints ["def f[T: Copyable](a: Array[T, 2], t: Tuple[List[T], Int]) -> Int:", "    return len(a) + t[1]"]
  ["var a: Array[Int, 2] = [1, 2]", "var t: Tuple[List[Int], Int] = ([1], 3)", "print(f(a, t))"] ["5"]
#guard prints ["def f[T: Copyable](o: Optional[T]) -> T:", "    return o.value().copy()"]
  ["var o: Optional[Int] = 3", "print(f(o), f(4))"] ["3 4"]
#guard prints ["def f[T: Copyable](h: def(T) thin -> Int) -> Int:", "    return 4",
  "def h(x: Int) -> Int:", "    return x"] ["print(f(h))"] ["4"]

-- A literal is the list or the array that the parameter asks for.
#guard prints (size ++ ["def h[T: Copyable](a: Array[List[T], 2]) -> Int:", "    return len(a[1])"])
  ["print(f([1, 2]), f([1.5, 2]), h([[True], []]))"] ["2 2 0"]
#guard rejects size ["print(f([1, True]))"] "typeMismatch"

-- A type parameter can be a list or an array, inferred or written.
#guard prints same [ints, "print(len(g(g(xs))), len(g[List[Int]](xs)), g(3))"] ["2 2 3"]
#guard (typeArg "List[Array[Int, 2]]").bind (·.toOption) == some (.list (.array .int 2))
#guard (typeArg "Array[Int, Int]").any (·.toOption.isNone)

-- The first argument that holds the parameter gives it, and another shape
-- does not convert.
#guard rejects ["def f[T: Copyable](xs: List[T], x: T) -> Int:", "    return 1"]
  [ints, "print(f(xs, True))"] "typeMismatch"
#guard rejects size ["print(f(3))"] "typeMismatch"
#guard rejects size ["var a: Array[Int, 2] = [1, 2]", "print(f(a))"] "typeMismatch"
#guard rejects ["def f[T: Copyable](xs: List[Int]) -> Int:", "    return 1"]
  [ints, "print(f(xs))"] "arityMismatch"

-- A list of what cannot be destroyed cannot be destroyed.
#guard rejects ["def f[T: Copyable](xs: List[T]) -> Int:", "    var ys = xs.copy()", "    return len(ys)"]
  [ints, "print(f(xs))"] "missingExplicitDestruction"
#guard prints ["def f[T: Copyable & Deinitable](xs: List[T]) -> Int:", "    var ys = xs.copy()",
  "    return len(ys)"] [ints, "print(f(xs))"] ["2"]

end MojoGrimoireTest.Check.GenericBinding
