import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoireProofs.Soundness.ScalarFunctions

/-!
Programs of scalar functions beside struct declarations. Each covered
program declares structs with no destructor, with fields, initializers
and methods that elaboration leaves as they are; its functions are
scalar, and no call in them runs code of a struct. It is source syntax,
is accepted, and elaborates to itself but for the ends of its values.
Each output is the reference compiler's.
-/

namespace MojoGrimoireTest.Soundness.StructDecls

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp MojoGrimoire.Parse
open MojoGrimoire.Soundness

/-- Whether the program's structs are those of the fragment: none
declares a destructor, and elaboration leaves each as it is. -/
private def fragmentStructs (p : Program) : Bool :=
  p.structs.all fun sd => !declaresDestructor sd && elabStruct p sd == sd

/-- Whether the program is in the fragment, source syntax, accepted, and
elaborated only by adding the ends of its values. -/
private def coveredProgram (p : Program) : Bool :=
  fragmentStructs p && p.funs.all scalarFun && p.funs.all (blockFree p ·.body) &&
    p.structs.all StructDecl.sourceSyntax && p.funs.all FunDecl.sourceSyntax &&
    (checkProgram p matches .ok ()) && stripProgram (elabProgram p) == p

/-- Whether the source parses to a covered program. -/
private def covered (source : String) : Bool :=
  match parse source with
  | .ok p => coveredProgram p
  | .error _ => false

/-- The outcome of checking and running the source with the given fuel. -/
private def outcome (source : String) (fuel : Nat) : Option Outcome :=
  (parse source).toOption.map (MojoGrimoire.Interp.run · fuel)

/-- Whether the source parses and is accepted. -/
private def accepted (source : String) : Bool :=
  (parse source).toOption.any (checkProgram · matches .ok ())

private def point : String :=
  "struct Point(Movable):\n    var x: Int\n    var y: Int\n\n" ++
  "    def __init__(out self, x: Int, y: Int):\n        self.x = x\n        self.y = y\n\n" ++
  "    def sum(self) -> Int:\n        return self.x + self.y\n\n" ++
  "    def shift(mut self, d: Int):\n        self.x = self.x + d\n\n\n"

private def methods : String :=
  point ++ "def double(x: Int) -> Int:\n    return x * 2\n\n\n" ++
  "def main():\n    var a: Int = 3\n    print(double(a), a + 1)\n"

private def fieldwise : String :=
  "@fieldwise_init\nstruct Inner(ImplicitlyCopyable):\n    var v: Int\n\n\n" ++
  "@fieldwise_init\nstruct Outer(Movable):\n    var inner: Inner\n    var flag: Bool\n\n\n" ++
  "def main():\n    var b: Bool = True\n    var n: Int = 0\n    while n < 3:\n        n = n + 1\n" ++
  "    if b:\n        print(n)\n    else:\n        print(0)\n"

private def names : String :=
  "struct Box(Movable):\n    var v: Int\n\n    def __init__(out self, v: Int):\n        self.v = v\n\n" ++
  "    def get(self) -> Int:\n        return self.v\n\n\n" ++
  "def get(x: Int) -> Int:\n    return x + 1\n\n\n" ++
  "def main():\n    var k: Int = get(4)\n    print(get(k), len(k))\n"

private def registerPassable : String :=
  "@fieldwise_init\nstruct Pair(TrivialRegisterPassable, ImplicitlyCopyable):\n    var a: Int\n" ++
  "    var b: Int\n\n    def total(self) -> Int:\n        return self.a + self.b\n\n\n" ++
  "def twice(mut x: Int):\n    x = x * 2\n\n\n" ++
  "def main():\n    var x: Int = 5\n    twice(x)\n    print(x)\n"

-- The fragment asks that elaboration leave each struct as it is. The ends
-- of values that it adds to a method take this program out.
#guard !covered methods
#guard covered fieldwise
#guard covered names
#guard covered registerPassable

#guard outcome methods 1000 == some (.finished ["6 4"])
#guard outcome fieldwise 1000 == some (.finished ["3"])
#guard outcome names 1000 == some (.finished ["6 1"])
#guard outcome registerPassable 1000 == some (.finished ["10"])

-- A call that constructs a struct runs its initializer, so the fragment
-- leaves it out, though the program is accepted.
private def construct : String :=
  "struct Box(Movable):\n    var v: Int\n\n    def __init__(out self, v: Int):\n        self.v = v\n\n\n" ++
  "def main():\n    Box(1)\n    print(1)\n"

#guard accepted construct
#guard !covered construct

-- A call of a struct's method as a function, `Box.get(…)`, runs code of
-- the struct, and inference makes such a call only for an operator or a
-- test, so a program of the fragment has none.
#guard (parse names).toOption.any fun p => !structFree p "Box.get" && structFree p "get"

-- A destructor is outside the fragment.
private def destructor : String :=
  "struct Noisy(Movable):\n    var v: Int\n\n    def __init__(out self, v: Int):\n        self.v = v\n\n" ++
  "    def __deinit__(deinit self):\n        print(self.v)\n\n\n" ++
  "def main():\n    print(2)\n"

#guard accepted destructor
#guard !covered destructor
#guard outcome destructor 1000 == some (.finished ["2"])

-- A method whose local struct dies before the method ends gains a drop
-- from elaboration, so the fragment leaves its struct out.
private def dropped : String :=
  "@fieldwise_init\nstruct Inner(Movable):\n    var v: Int\n\n\n" ++
  "struct Outer(Movable):\n    var v: Int\n\n    def __init__(out self, v: Int):\n        self.v = v\n\n" ++
  "    def make(self) -> Int:\n        var i = Inner(self.v)\n        var k: Int = i.v\n        return k\n\n\n" ++
  "def main():\n    print(3)\n"

#guard accepted dropped
#guard !covered dropped
#guard outcome dropped 1000 == some (.finished ["3"])

end MojoGrimoireTest.Soundness.StructDecls
