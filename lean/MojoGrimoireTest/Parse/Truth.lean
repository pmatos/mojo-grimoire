import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of `and`, `or`, `not` and conditions on `Int` and list operands
(#187). The compiler tests such an operand with its `__bool__`: `and` and
`or` on two operands of the same type give the one that decides, of that
type, and on operands of different types a `Bool`. Inference tests an
operand beside one of another type with `truth`, as it does a condition,
and borrows a bare `p^` there. Each expected outcome is the pinned
compiler's, probed on the nightly 1.3.0.dev2026111905.
-/

namespace MojoGrimoireTest.Parse.Truth

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations at the start of `main`. -/
private def decls : List String :=
  ["var x = 2", "var z = 0", "var b = True", "var xs: List[Int] = [1]"]

/-- Parses a program whose `main` holds `decls` and the lines `ls`. -/
private def prog (ls : List String) : Option Program :=
  (parse ("\n".intercalate ("def main():" :: (decls ++ ls).map ("    " ++ ·)))).toOption

/-- The last statement of `main`, once inferred. -/
private def last (ls : List String) : Option Stmt :=
  (prog ls).bind fun p => (p.funs.find? (·.name == "main")).bind (·.body.getLast?)

/-- Parses, checks and runs a `main` of `decls` and the lines `ls`. -/
private def runMain (ls : List String) : Option Outcome := (prog ls).map (run · 100000)

private def x : Expr := .place (.var "x")
private def xs : Expr := .place (.var "xs")

-- Operands of the same type stay as they are; beside one of another
-- type, an `Int` or a list is tested, and a transfer borrowed.
#guard last ["print(x and z)"] == some (.print [.binary .and x (.place (.var "z"))])
#guard last ["print(x or b)"] == some (.print [.binary .or (.unary .truth x) (.place (.var "b"))])
#guard last ["print(xs and x)"] == some (.print [.binary .and (.unary .truth xs) (.unary .truth x)])
#guard last ["print(not xs^)"] == some (.print [.unary .not (.place (.transferred (.var "xs")))])
#guard last ["if xs^:", "    pass"] ==
  some (.ifElse (.unary .truth (.place (.transferred (.var "xs")))) [.pass] [])
#guard last ["while x:", "    x -= 1"] matches some (.whileLoop (.unary .truth _) _)
#guard last ["if b:", "    pass"] == some (.ifElse (.place (.var "b")) [.pass] [])

-- What the compiler prints.
#guard runMain ["print(x and z, z or x, x and 3, 0 or x, 1 and 2)"] ==
  some (.finished ["0 2 3 2 2"])
#guard runMain ["print(not x, not z, not xs, x and b, xs or z)"] ==
  some (.finished ["False True False True True"])
#guard runMain ["var r = x and z", "r += 5", "print(r)"] == some (.finished ["5"])
#guard runMain ["if x and z:", "    print(1)", "elif xs:", "    print(2)"] == some (.finished ["2"])
#guard runMain ["var r = not xs^", "print(r, len(xs))"] == some (.finished ["False 1"])

-- Two lists of the same type: the operand that decides is copied, and a
-- list is not implicitly copyable. A declared type must fit the result.
#guard runMain ["var ys: List[Int] = [2]", "print(len(xs and ys))"] matches
  some (.rejected ⟨"main", .implicitCopy _⟩)
#guard runMain ["var r: Int = x and b"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["var r: Bool = x and z"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["print((x and b) + 1)"] matches some (.rejected ⟨"main", .missingMethod ..⟩)

/-- A struct whose `__bool__` returns an `Int`. -/
private def bi : List String :=
  ["@fieldwise_init", "struct BI(ImplicitlyCopyable):", "    var n: Int",
   "    def __bool__(self) -> Int:", "        return self.n"]

-- Not yet: `not` of a struct whose `__bool__` returns an `Int`, which the
-- compiler inverts with `__invert__`, printing `-3` (#420). The model keeps
-- the `typeMismatch` it gave before #187.
#guard ((parse ("\n".intercalate (bi ++ ["def main():", "    var s = BI(2)",
    "    print(not s)"]))).toOption.map (run · 100000)) matches
  some (.rejected ⟨"main", .typeMismatch ..⟩)

-- Not yet: a constant test that an integer literal gives, which the
-- compiler folds, and code it makes dead is no use of what it names: the
-- pin destroys a value used only there earlier than the model (#346). The
-- model keeps the `typeMismatch` it gave before #187, unless the dead
-- operand is a literal.
#guard runMain ["var r = 1 or len(xs)"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["var r = True or len(xs)"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["if 0:", "    print(len(xs))"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["print(1 or 2, 0 or x, not 0)"] == some (.finished ["1 2 True"])
-- So does any test of an `Int` or a list in a function that holds such a
-- test, a `Bool` literal one or one the compiler folds from `and` and `or`.
#guard runMain ["if False:", "    print(not len(xs))"] matches
  some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["var r = True or not len(xs)"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["var r = (1 or 0) or len(xs)"] matches some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["if 1 < 2:", "    print(x and z)", "else:", "    print(len(xs))"] matches
  some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["var t = True", "if t:", "    print(x and z)", "else:", "    print(len(xs))"] ==
  some (.finished ["0"])
#guard runMain ["if True == False:", "    print(len(xs))", "print(x and z)"] matches
  some (.rejected ⟨"main", .typeMismatch ..⟩)
-- Whichever body of the program holds the constant test (#346).
#guard ((parse ("\n".intercalate ["def h(k: Int) -> Bool:", "    return not k", "def main():",
    "    var b = True", "    if False:", "        print(b)", "    print(h(1))"])).toOption.map
    (run · 100000)) matches some (.rejected ⟨"h", .typeMismatch ..⟩)

-- The checker computes an integer literal expression as the interpreter
-- does (`Folding.run`), and a program that holds one that the compiler,
-- at full precision, computes differently keeps its `Int` tests rejected
-- (#433).
#guard [0, 1, -1, 2 ^ 63 - 1, 2 ^ 63, -(2 ^ 63), -(2 ^ 63) - 1, 2 ^ 64 + 1, 3 * 2 ^ 64 - 5].all
  fun n => Int.bmod n (2 ^ 64) == wrap n
#guard runMain ["print(not (4611686018427387904 * 4))"] matches
  some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["var r = ((4611686018427387904 * 4) == 0) or True", "print(x and z)"] matches
  some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["print(x + 9223372036854775808)", "print(x and z)"] matches
  some (.rejected ⟨"main", .typeMismatch ..⟩)
#guard runMain ["print(not (9223372036854775807 + 1 - 1))"] == some (.finished ["False"])

end MojoGrimoireTest.Parse.Truth
