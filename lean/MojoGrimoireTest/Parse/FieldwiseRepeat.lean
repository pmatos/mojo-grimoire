import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of an explicit `__init__` of a `@fieldwise_init` struct (#449). One that
repeats the initializer the compiler synthesizes from the fields is rejected,
"'S' has an explicitly declared fieldwise initializer", which is `duplicate`;
any other is an overload of the synthesized one. Each verdict is the pinned
compiler's, but the `mut` overloads whose fields are each an `Int` or a
`Bool`, on which the pin crashes: the model follows the nightly
1.4.0.dev2026121615, which accepts them as overloads, but ranks them as the
pin ranks the shapes that it runs (D-0016, #1584). The
model rejects a `None` field before it looks for a repeat (#183). Suite
programs in `tests/conformance/rejected/fieldwise_init_*` and
`tests/conformance/order/type_*fieldwise_repeated*` hold the shapes that the
pin rejects.
-/

namespace MojoGrimoireTest.Parse.FieldwiseRepeat

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- How the driver reads the program whose lines are `ls`. -/
private def readLines (ls : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate ls)

/-- The outcome of a run of the program whose lines are `ls`, once read as
the driver reads it; `none` when it is not read. -/
private def runLines (ls : List String) : Option Outcome :=
  match readLines ls with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- Whether the program whose lines are `ls` is read, and its last
`__init__` is no repeat of the synthesized initializer, nor a replaced one:
the checker does not reject it as `duplicate`. -/
private def overload (ls : List String) : Bool :=
  match readLines ls with
  | .ok prog => !prog.structs.any repeatedFieldwise
  | .error _ => false

/-- `@fieldwise_init struct S` with the fields `fs`, each a line, then an
`__init__` of the parameters `ps` after `out self`, on the line after the
fields, whose body assigns `self` from `inits`, then `main`, which builds
nothing. -/
private def fieldwise (fs : List String) (ps : String) (inits : List String) : List String :=
  ["@fieldwise_init", "struct S:"] ++ fs.map ("    " ++ ·) ++
    [s!"    def __init__(out self{ps}):"] ++ inits.map ("        " ++ ·) ++
    ["def main():", "    print(1)"]

/-- One field `x: Int`, and an `__init__` of the parameters `ps`. -/
private def oneInt (ps : String) : List String :=
  fieldwise ["var x: Int"] ps ["self.x = 7"]

/-- The fields `x: Int` and `y: Bool`, and an `__init__` of the parameters
`ps`. -/
private def intBool (ps : String) : List String :=
  fieldwise ["var x: Int", "var y: Bool"] ps ["self.x = 7", "self.y = False"]

/-- The fields `x: Int` and `xs: List[Int]`, and an `__init__` of the
parameters `ps`. -/
private def intList (ps : String) : List String :=
  fieldwise ["var x: Int", "var xs: List[Int]"] ps ["self.x = 7", "self.xs = List[Int]()"]

private def repeated : Option Outcome := some (.rejected ⟨"S", .duplicate "__init__"⟩)

-- A repeat: the fields' types in order, each `imm` or `var`, whatever the
-- names, with no fields too.
#guard runLines (oneInt ", x: Int") == repeated
#guard runLines (oneInt ", var x: Int") == repeated
#guard runLines (oneInt ", a: Int") == repeated
#guard runLines (intBool ", x: Int, y: Bool") == repeated
#guard runLines (intBool ", x: Int, var y: Bool") == repeated
#guard runLines (intBool ", var x: Int, y: Bool") == repeated
#guard runLines (intList ", x: Int, xs: List[Int]") == repeated
#guard runLines (intList ", var x: Int, xs: List[Int]") == repeated
#guard runLines (fieldwise [] "" ["print(0)"]) == repeated
#guard runLines (fieldwise ["var xs: List[Int]"] ", var xs: List[Int]"
  ["self.xs = List[Int]()"]) == repeated
-- The pin crashes on an overload with `mut` when every parameter is `imm` or
-- `mut` and every field an `Int` or a `Bool`; the nightly 1.4.0.dev2026121615
-- accepts it as an overload (D-0016).
#guard overload (oneInt ", mut x: Int")
#guard overload (intBool ", mut x: Int, mut y: Bool")
#guard overload (intBool ", mut x: Int, y: Bool")
#guard overload (intBool ", x: Int, mut y: Bool")
#guard overload (fieldwise ["var b: Bool"] ", mut b: Bool" ["self.b = False"])

-- The reproducer of #1584 ranks the two initializers as the pin does for the
-- shapes that it runs, such as `mut x: Int, xs: List[Int]`: the synthesized
-- one takes an `Int` like `imm`, so a variable takes it too. That nightly
-- ranks it like `var` and prints `7 4`; the human ruled on 2026-12-17 to keep
-- the pin's ranking until the pin moves (#1584).
#guard runLines ["@fieldwise_init", "struct S:", "    var x: Int",
  "    def __init__(out self, mut x: Int):", "        self.x = 7",
  "def main():", "    var s = S(4)", "    print(s.x)", "    var k = 4",
  "    var t = S(k)", "    print(t.x, k)"] == some (.finished ["4", "4 4"])

-- Overloads of the synthesized initializer, which the pin accepts, are no
-- repeat: other types, another number of parameters, `ref`, `var` beside
-- `mut`, and `mut` with a field of another type.
#guard overload (oneInt ", x: Bool")
#guard overload (oneInt ", ref x: Int")
#guard overload (oneInt ", x: Int, k: Int")
#guard overload (intBool ", y: Bool, x: Int")
#guard overload (intBool ", x: Int")
#guard overload (intBool ", var x: Int, mut y: Bool")
#guard overload (intBool ", mut x: Int, var y: Bool")
#guard overload (intBool ", mut x: Int, ref y: Bool")
#guard overload (intBool ", x: Int, ref y: Bool")
#guard overload (intList ", mut x: Int, xs: List[Int]")
#guard overload (intList ", x: Int, mut xs: List[Int]")
#guard overload (fieldwise ["var xs: List[Int]"] ", mut xs: List[Int]"
  ["self.xs = List[Int]()"])

-- With two explicit initializers, a repeat rejects the struct, before or
-- after the other.
#guard runLines ["@fieldwise_init", "struct S:", "    var x: Int",
  "    def __init__(out self, x: Int):", "        self.x = 7",
  "    def __init__(out self, x: Bool):", "        self.x = 8",
  "def main():", "    print(1)"] == repeated
#guard runLines ["@fieldwise_init", "struct S:", "    var x: Int",
  "    def __init__(out self, x: Bool):", "        self.x = 8",
  "    def __init__(out self, x: Int):", "        self.x = 7",
  "def main():", "    print(1)"] == repeated

-- The compiler reports the repeat when it resolves the struct: after the
-- struct's fields, before its methods of one name and before the bodies of
-- later functions, and when a struct before it resolves it through a list.
#guard runLines ["@fieldwise_init", "struct S:", "    var x: Int", "    var x: Int",
  "    def __init__(out self, x: Int, y: Int):", "        self.x = 7",
  "def main():", "    print(1)"] == some (.rejected ⟨"S", .duplicate "x"⟩)
#guard runLines ["@fieldwise_init", "struct S:", "    var x: Int",
  "    def __init__(out self, x: Int):", "        self.x = 7",
  "def f():", "    print(zz)", "def main():", "    print(1)"] == repeated
#guard runLines ["def f():", "    print(zz)", "@fieldwise_init", "struct S:", "    var x: Int",
  "    def __init__(out self, x: Int):", "        self.x = 7",
  "def main():", "    print(1)"] == some (.rejected ⟨"f", .unknownVariable "zz"⟩)
#guard runLines ["struct A:", "    var bs: List[S]", "    def __init__(out self):",
  "        self.bs = List[S]()", "def f():", "    print(zz)",
  "@fieldwise_init", "struct S(Copyable):", "    var x: Int",
  "    def __init__(out self, x: Int):", "        self.x = 7",
  "def main():", "    print(1)"] == repeated

-- A struct that repeats the initializer synthesizes none, so it does not
-- wait for what its fields reach: the repeat comes before a bad
-- initializer reached through a field (#1394), and no field of it fails to
-- move. A field of the struct type itself resolves nothing (#757).
private def withField (t : String) (later : List String) : List String :=
  ["@fieldwise_init", "struct R(Movable):", s!"    var a: {t}",
    s!"    def __init__(out self, var a: {t}):", "        self.a = a^"] ++
    later ++ ["def main():", "    pass"]

private def badInit := ["struct M(Movable):", "    var x: Int",
  "    def __init__(self):", "        pass"]

#guard runLines (withField "Array[R, 2]" []) ==
  some (.rejected ⟨"R", .duplicate "__init__"⟩)
#guard runLines (withField "Array[S, 2]" ["@fieldwise_init", "struct S(Movable):",
  "    var b: Array[R, 2]"]) == some (.rejected ⟨"R", .duplicate "__init__"⟩)
#guard runLines (withField "List[M]" badInit) == some (.rejected ⟨"R", .duplicate "__init__"⟩)
#guard runLines (withField "M" badInit) == some (.rejected ⟨"R", .duplicate "__init__"⟩)

-- An `__init__` that returns a value is no repeat: the declaration is a
-- syntax error, as the compiler fails to parse it.
#guard (readLines ["@fieldwise_init", "struct S:", "    var x: Int",
  "    def __init__(out self, var x: Int) -> Int:", "        self.x = 7", "        return 1",
  "def main():", "    print(1)"]) matches .error (.syntax ⟨4, "functions must not declare both an 'out' argument and a return type"⟩)

end MojoGrimoireTest.Parse.FieldwiseRepeat
