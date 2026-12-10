import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a program's struct that takes the name of a builtin type (#452):
the compiler binds the name in every type of the program to the struct, so
`Int`, `Bool` and `NoneType` are the struct wherever they stand, before its
declaration too. A literal keeps the builtin type: an `IntLiteral` is not
the struct named `Int`, and `True` is not the struct named `Bool`. `Int(…)`
of such a struct constructs the struct. `List[…]` or `Array[…]` of a struct
of that name is outside the subset, since the struct takes no type
arguments.
-/

namespace MojoGrimoireTest.Parse.BuiltinNames

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The program whose lines are `ls`, as the driver reads it. -/
private def parsed (ls : List String) : Option Program :=
  (parse ("\n".intercalate ls)).toOption

/-- The parameters of the function `f` in the program whose lines are `ls`. -/
private def paramsOf (ls : List String) (f : Name) : Option (List Param) :=
  (parsed ls).bind fun prog => (prog.funs.find? (·.name == f)).map (·.params)

/-- The result of the function `f` in the program whose lines are `ls`. -/
private def resultOf (ls : List String) (f : Name) : Option Ty :=
  (parsed ls).bind fun prog => (prog.funs.find? (·.name == f)).map (·.result)

/-- Whether the program whose lines are `ls` is outside the subset as the
construct `m`, at the line `n`. -/
private def outside (ls : List String) (n : Nat) (m : String) : Bool :=
  match parseSubset ("\n".intercalate ls) with
  | .error (.outside o) => o == ⟨n, m⟩
  | _ => false

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate ls)).toOption.map (run · 100000)

/-- The rejection of the function `f` with the error `e`. -/
private def rejects (f : Name) (e : CheckError) : Option Outcome := some (.rejected ⟨f, e⟩)

-- The name of a builtin type in a type is the struct of the program, before
-- the struct's declaration too, and in the elements of a list.
#guard paramsOf ["def f(a: Int):", "    pass", "struct Int(Movable):", "    var b: Bool"] "f" ==
  some [⟨.read, "a", .struct "Int"⟩]
#guard resultOf ["def f() -> ref [a] Int:", "    return a",
    "def g(a: Int):", "    pass", "struct Int(Movable):", "    var b: Bool"] "f" ==
  some (.struct "Int")
#guard paramsOf ["struct Bool(Movable):", "    var n: Int", "def f(a: Bool):", "    pass"] "f" ==
  some [⟨.read, "a", .struct "Bool"⟩]
#guard paramsOf ["struct Int(Movable):", "    var b: Bool",
    "def f(a: List[Int]):", "    pass"] "f" ==
  some [⟨.read, "a", .list (.struct "Int")⟩]
-- Without such a struct the names stay the builtin types.
#guard paramsOf ["def f(a: Int, b: Bool, c: List[Int]):", "    pass"] "f" ==
  some [⟨.read, "a", .int⟩, ⟨.read, "b", .bool⟩, ⟨.read, "c", .list .int⟩]
-- A literal keeps the builtin type, which the struct does not take.
#guard (parsed ["struct Int(Movable):", "    var b: Bool", "def main():",
    "    var x = 5"]).bind (fun prog =>
      (prog.funs.find? (·.name == "main")).bind fun fd =>
        fd.body.head?.map fun st => match st with
          | .decl _ t _ => t
          | _ => .unknown) == some .int

-- `List[…]` or `Array[…]` of a struct of that name is outside the subset.
#guard outside ["struct List(Movable):", "    var b: Int", "def f(a: List[Int]):",
    "    pass", "def main():", "    print(\"ran\")"] 3 (outsideShadow "List")
#guard outside ["struct Array(Movable):", "    var b: Int", "def f(a: Array[Int, 3]):",
    "    pass", "def main():", "    print(\"ran\")"] 3 (outsideShadow "Array")
#guard outside ["struct List(Movable):", "    var b: Int", "def main():",
    "    var x = List[Int]()"] 4 (outsideShadow "List")
-- Declaring the struct without applying it is in the subset.
#guard runLines ["struct List(Movable):", "    var b: Int", "def main():",
    "    print(\"ran\")"] == some (.finished ["ran"])

-- The issue's program: `a` is the struct, which has a memory origin.
#guard runLines ["struct Int(Movable):", "    var b: Bool",
    "def same(a: Int) -> ref [a] Int:", "    return a",
    "def main():", "    print(\"ran\")"] == some (.finished ["ran"])
-- A value of the struct is not used by value: it is copied only through
-- its conformance, and a `read` parameter's place is the struct's.
#guard runLines ["@fieldwise_init", "struct Int(ImplicitlyCopyable):", "    var b: Bool",
    "def same(a: Int) -> ref [a] Int:", "    return a",
    "def main():", "    var x = Int(True)", "    var y = same(x)",
    "    print(y.b)"] == some (.finished ["True"])
-- A list of the struct, and its element's field.
#guard runLines ["@fieldwise_init", "struct Int(Movable):", "    var b: Bool",
    "def main():", "    var l = [Int(True), Int(False)]", "    print(l[0].b)"] ==
  some (.finished ["True"])
-- `NoneType` is the struct too, and `Bool` is the builtin in a type that is
-- not the struct's name.
#guard runLines ["@fieldwise_init", "struct NoneType(Movable):", "    var b: Bool",
    "def f(a: NoneType) -> Bool:", "    return a.b", "def main():",
    "    print(f(NoneType(True)))"] == some (.finished ["True"])
-- A literal beside the struct: `Int` of the name does not take an
-- `IntLiteral`.
#guard runLines ["struct Int(Movable):", "    var b: Bool", "def main():",
    "    var x = 5", "    print(x + 1)"] == some (.finished ["6"])
-- The struct named `Bool` is not the literal `True`.
#guard runLines ["@fieldwise_init", "struct Bool(Movable):", "    var n: Int",
    "def f(a: Bool) -> Int:", "    return a.n", "def main():",
    "    print(f(Bool(7)))"] == some (.finished ["7"])

-- An `IntLiteral` does not convert to the struct named `Int`.
#guard runLines ["struct Int(Movable):", "    var b: Bool", "def main():",
    "    var x: Int = 5", "    print(\"ran\")"] == rejects "main" (.typeMismatch (.struct "Int") .int)
-- Nor does `True` convert to the struct named `Bool`.
#guard runLines ["struct Bool(Movable):", "    var n: Int", "def f(a: Bool):",
    "    pass", "def main():", "    f(True)"] == rejects "main" (.typeMismatch (.struct "Bool") .bool)
-- Nor does an `IntLiteral` return as the struct named `Int`.
#guard runLines ["struct Int(Movable):", "    var b: Bool", "def f() -> Int:",
    "    return 5", "def main():", "    print(\"ran\")"] ==
  rejects "f" (.typeMismatch (.struct "Int") .int)

end MojoGrimoireTest.Parse.BuiltinNames
