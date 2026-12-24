import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of variants (#2059): which type a value has in one, reading, changing
and taking it, when values move, are copied and die, and what is rejected.
Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/variant/` records it.
-/

namespace MojoGrimoireTest.Parse.Variants

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its moves and its death, and a
copy of one adds 100 to its number. -/
private def pre : List String :=
  ["from std.utils import Variant", "struct T(Copyable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __init__(out self, *, copy: Self):", "        self.n = copy.n + 100",
   "    def __init__(out self, *, deinit move: Self):", "        print(\"move\", move.n)", "        self.n = move.n",
   "    def __deinit__(deinit self):", "        print(\"del\", self.n)"]

/-- The program of `pre` and a `main` whose body is `body`. -/
private def program (body : List String) : Except SyntaxError Program :=
  parse ("\n".intercalate (pre ++ "def main() raises:" :: body.map ("    " ++ ·)))

/-- Runs the program of `body`; a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match program body with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for the program of `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match program body with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

-- A value has its own type in a variant, and an assignment changes the type.
#guard runMain ["var v = Variant[Int, String](4)", "print(v, v[Int] + 1, v.isa[Int]())", "v = \"a\"",
    "print(v, v.isa[Int](), v[String].upper())"] ==
  some (.finished ["4 5 True", "a False A"])

-- The place of the value can be changed, in part too.
#guard runMain ["var v = Variant[Int, List[Int]](4)", "v[Int] += 3", "print(v)", "var xs: List[Int] = [1, 2]", "v = xs^",
    "v[List[Int]].append(3)", "v[List[Int]][0] = 9", "print(v)"] ==
  some (.finished ["7", "[9, 2, 3]"])

-- Asking stops the program when the value has another type of the variant.
#guard (runMain ["var v = Variant[Int, String](4)", "print(v[String])"]) matches some (.failed ..)

-- A value moves in once, and `set` destroys the old one first.
#guard runMain ["var v = Variant[Int, T](T(1))", "print(\"set\")", "v.set(T(2))", "print(v[T].n)"] ==
  some (.finished ["move 1", "set", "del 1", "move 2", "2", "del 2"])

-- `unwrap` moves the value out, `replace` the old value for the new one.
#guard runMain ["var v = Variant[Int, T](T(1))", "var old = v.replace[Int, T](5)", "print(old.n, v.isa[Int]())",
    "print(v^.unwrap[Int]())"] ==
  some (.finished ["move 1", "move 1", "move 1", "1 True", "del 1", "5"])

-- Variants of the same types are equal when the types and the values are.
#guard runMain ["var a = Variant[Int, String](4)", "var b = Variant[Int, String](\"4\")",
    "print(a == a, a == b, a != b)"] ==
  some (.finished ["True False True"])

-- `NoneType()` can be a value, a temporary variant can be asked.
#guard runMain ["var v = Variant[Int, NoneType](NoneType())", "print(v, v.isa[NoneType]())",
    "print(Variant[Int, String](3)[Int])"] ==
  some (.finished ["None True", "3"])

-- Lists and dictionaries convert what they are given.
#guard runMain ["var xs: List[Variant[Int, String]] = [1, \"a\"]", "print(len(xs), xs[1], xs[0][Int])",
    "var d = Dict[Variant[Int, String], Int]()", "d[\"a\"] = 1", "print(d[\"a\"])"] ==
  some (.finished ["2 a 1", "1"])

-- A type that the variant does not have is an error of the instantiation.
#guard (rejection ["var v = Variant[Int, String](4.5)"]) matches some (.violatedConstraint ..)
#guard (rejection ["var v = Variant[Int, String](4)", "print(v[Bool])"]) matches some (.violatedConstraint ..)
#guard (rejection ["var v = Variant[Int, String](4)", "print(v[Bool])", "var x: Int = \"a\""]) matches some (.typeMismatch ..)

-- What takes one type takes no other number of them, and no value.
#guard (rejection ["var v = Variant[Int, String](4)", "print(v[Int, String])"]) matches some (.arityMismatch ..)
#guard (rejection ["var v = Variant[Int, String](4)", "print(v[0])"]) matches some (.typeMismatch ..)

-- A variant is copied as its types are.
#guard (rejection ["var v = Variant[Int, T](4)", "var w = v", "print(v.isa[Int](), w.isa[Int]())"]) matches some (.implicitCopy ..)
#guard (rejection ["var v = Variant[Int, T](4)", "print(v == v)"]) matches some (.violatedConstraint ..)

end MojoGrimoireTest.Parse.Variants
