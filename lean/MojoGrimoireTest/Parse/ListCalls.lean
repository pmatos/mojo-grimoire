import MojoGrimoire.Parse.Subset
import MojoGrimoire.Driver.Main

/-!
Tests of the constructors of a list by keyword, of its operators, and of
`try_index` and `deinit_with` (#1891), which the library writes in Mojo.
Each expected output is the pinned compiler's; the probes under
`tests/sweep/list-members/` hold many more.
-/

namespace MojoGrimoireTest.Parse.ListCalls

open MojoGrimoire MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What the program whose `main` has the body `body` does. `T` is a struct
whose copy, move and destruction each print, and `NC` one that cannot be
copied. -/
private def outcome (body : List String) : Option Outcome :=
  let lines := ["struct T(Copyable):", "    var n: Int",
    "    def __init__(out self, n: Int):", "        self.n = n",
    "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 10",
    "        print(\"c\", copy.n)",
    "    def __init__(out self, *, deinit move: Self):", "        self.n = move.n",
    "        print(\"m\", move.n)",
    "    def __deinit__(deinit self):", "        print(\"d\", self.n)",
    "struct NC(Movable):", "    var n: Int",
    "    def __init__(out self):", "        self.n = 0",
    "    def __eq__(self, other: Self) -> Bool:", "        return True",
    "def two() -> Int:", "    print(\"two\")", "    return 2",
    "def eat(var x: T):", "    print(\"eat\", x.n)",
    "def look(x: T):", "    print(\"look\", x.n)",
    "def main():"] ++ body.map ("    " ++ ·)
  match parseSubset ("\n".intercalate lines) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- What the program prints, on one line. -/
private def printed (body : List String) : Option String :=
  match outcome body with
  | some (.finished out) => some (" ".intercalate out)
  | _ => none

/-- The class of the error that rejects the program in `main`. -/
private def rejected (body : List String) : Option String :=
  match outcome body with
  | some (.rejected ⟨"main", e⟩) => some (Driver.CheckError.className e)
  | _ => none

-- `length` and `fill`: copies of a borrowed value, and no spare room.
#guard printed
    ["var xs = List[T](length=2, fill=T(1))", "print(\"|\", len(xs), xs.capacity())"] ==
  some "c 1 c 1 d 1 d 11 d 11 | 2 2"

-- The arguments run in the order of the text.
#guard printed
    ["var v = T(3)", "print(\"|\")", "var xs = List[T](fill=v, length=two())",
     "print(\"|\", v.n, xs[1].n)"] ==
  some "| two c 3 c 3 | 3 13 d 13 d 13 d 3"

-- With no type written, the elements have the type of `fill`.
#guard printed
    ["var xs = List(length=2, fill=7)", "print(xs, len(xs))"] ==
  some "[7, 7] 2"

-- `capacity` makes room, and no element.
#guard printed
    ["var xs = List[T](capacity=3)", "xs.append(T(1))", "xs.append(T(2))",
     "print(\"|\", len(xs), xs.capacity())"] ==
  some "m 1 m 2 d 1 d 2 | 2 3"

-- `copy` copies a list, and `move` takes it.
#guard printed
    ["var xs: List[T] = [T(1)]", "print(\"|\")", "var ys = List[T](copy=xs)",
     "print(\"|\", xs[0].n)", "var zs = List[T](move=xs^)", "print(\"|\", ys[0].n, zs[0].n)"] ==
  some "m 1 | c 1 | 1 | 11 1 d 1 d 11"

-- An array takes `fill` too, and moves none of the copies.
#guard printed
    ["var a = Array[T, 2](fill=T(1))", "print(\"|\", a[1].n)"] ==
  some "c 1 c 1 d 1 | 11 d 11 d 11"

-- `+` copies its left operand and takes its right one.
#guard printed
    ["var xs: List[T] = [T(1)]", "var ys: List[T] = [T(2)]", "print(\"|\")",
     "var zs = xs + ys^", "print(\"|\", len(zs), xs[0].n)"] ==
  some "m 1 m 2 | c 1 m 11 m 2 d 11 d 2 | 2 1 d 1"

-- `+=` takes the elements of the right operand.
#guard printed
    ["var xs: List[T] = [T(1)]", "var ys: List[T] = [T(2)]", "print(\"|\")", "xs += ys^",
     "print(\"|\", len(xs))"] ==
  some "m 1 m 2 | m 1 m 2 d 1 d 2 | 2"

-- `*=` copies the list aside, and `*` copies it first.
#guard printed
    ["var xs: List[T] = [T(1)]", "print(\"|\")", "xs *= 2", "print(\"|\")", "var ys = xs * 1",
     "print(\"|\", len(ys), len(xs))"] ==
  some "m 1 | c 1 m 1 c 11 d 11 | c 1 c 21 c 11 c 31 d 21 d 41 d 11 d 31 d 1 d 21 | 2 2"

-- A list repeated no times is empty.
#guard printed
    ["var xs: List[Int] = [1, 2]", "print(xs * 0, xs * -1, xs * 3)", "xs *= 0",
     "print(xs, xs.__add__([5]))"] ==
  some "[] [] [1, 2, 1, 2, 1, 2] [] [5]"

-- `try_index` gives an `Optional`, empty where `index` raises.
#guard printed
    ["var xs: List[Int] = [4, 5, 4]",
     "print(xs.try_index(4), xs.try_index(6), xs.try_index(4, 1), xs.try_index(5, 0, 1))"] ==
  some "0 None 2 None"

-- `deinit_with` hands over each element, with no move.
#guard printed
    ["var xs: List[T] = [T(1), T(2)]", "print(\"|\")", "xs^.deinit_with(eat)",
     "var ys: List[T] = [T(3)]", "print(\"|\")", "ys^.deinit_with(look)"] ==
  some "m 1 m 2 | eat 1 d 1 eat 2 d 2 m 3 | look 3 d 3"

-- `fill` needs `length`, and other names fit nothing.
#guard rejected ["var xs = List[Int](fill=1)"] == some "noMatchingInit"
#guard rejected ["var xs = List[Int](length=1, fill=\"a\")"] == some "noMatchingInit"
#guard rejected ["var xs = List[Int](size=1)"] == some "noMatchingInit"
#guard rejected ["var xs = List(capacity=1)"] == some "noMatchingInit"

-- The elements must be copyable.
#guard rejected ["var xs = List[NC](length=1, fill=NC())"] == some "noMatchingInit"
#guard rejected ["var xs = List[NC]()", "var ys = xs + List[NC]()"] == some "violatedConstraint"
#guard rejected ["var xs = List[NC]()", "xs *= 2"] == some "violatedConstraint"

-- The right operand is a list, or an `Int` for `*`.
#guard rejected ["var xs: List[Int] = [1]", "print(xs + 1)"] == some "typeMismatch"
#guard rejected ["var xs: List[Int] = [1]", "print(xs * \"a\")"] == some "typeMismatch"

-- `try_index` compares, and needs a value.
#guard rejected ["var xs = List[NC]()", "print(xs.try_index(NC()))"] == some "violatedConstraint"
#guard rejected ["var xs: List[Int] = [1]", "print(xs.try_index())"] == some "arityMismatch"

end MojoGrimoireTest.Parse.ListCalls
