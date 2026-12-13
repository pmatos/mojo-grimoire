import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
The shape of a destructor, `__deinit__` or its older name `__del__`: one
parameter of the struct's type, passed `deinit` or `var`, and no result,
checked where the compiler resolves the struct's declaration, after its
fields' names and before their types and its initializers (#364). A
struct may declare it once; a second declaration is a redefinition, and
its own shape is checked first.
-/

namespace MojoGrimoireTest.Check.DeinitShape

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def verdict (p : Program) : Option CheckError :=
  match checkProgram p with
  | .ok () => none
  | .error r => some r.error

/-- The destructor `def __deinit__(conv self)`. -/
private def dtorOf (conv : Conv) : FunDecl :=
  ⟨"__deinit__", [⟨conv, "self", .struct "A"⟩], .noneType, [], none, false⟩

/-- `struct A(Movable): var x: Int` with the fields `fields` and the
destructor declarations `fds`, whose last body is the destructor's. -/
private def structWith (fields : List (Name × Ty)) (fds : List FunDecl) : Program :=
  { structs := [{ name := "A", fields, copying := .none, fieldwiseInit := false, init := none,
                  deinit := fds.reverse.head?.map (·.body), methods := [], replacedInits := fds }],
    funs := [⟨"main", [], .noneType, [.print [.int 1]], none, false⟩] }

/-- `struct A` with a single destructor declaration `fd` and one `Int` field. -/
private def dtor (fd : FunDecl) : Program := structWith [("x", .int)] [fd]

-- The conventions a destructor takes: `deinit` and `var`; the parameter may
-- be named anything.
#guard verdict (dtor (dtorOf .deinit)) == none
#guard verdict (dtor (dtorOf .owned)) == none
#guard verdict (dtor ⟨"__deinit__", [⟨.deinit, "this", .struct "A"⟩], .noneType, [], none, false⟩) == none

-- Any other convention is `invalidSelf`, as is a missing `self` or one of
-- another type.
#guard verdict (dtor (dtorOf .read)) == some (.invalidSelf "__deinit__")
#guard verdict (dtor (dtorOf .mutable)) == some (.invalidSelf "__deinit__")
#guard verdict (dtor (dtorOf .ref)) == some (.invalidSelf "__deinit__")
#guard verdict (dtor (dtorOf .out)) == some (.invalidSelf "__deinit__")
#guard verdict (dtor ⟨"__deinit__", [], .noneType, [], none, false⟩) == some (.invalidSelf "__deinit__")
#guard verdict (dtor ⟨"__deinit__", [⟨.deinit, "self", .int⟩], .noneType, [], none, false⟩) ==
  some (.invalidSelf "__deinit__")

-- A second parameter is `arityMismatch`, and a result is `invalidReturn`.
#guard verdict (dtor ⟨"__deinit__", [⟨.deinit, "self", .struct "A"⟩, ⟨.read, "y", .int⟩],
    .noneType, [], none, false⟩) == some (.arityMismatch "__deinit__" 1 2)
#guard verdict (dtor ⟨"__deinit__", [⟨.deinit, "self", .struct "A"⟩], .int,
    [.ret (some (.int 3))], none, false⟩) == some (.invalidReturn "__deinit__")

-- A second declaration is a redefinition, and its own shape is checked
-- first.
#guard verdict (structWith [("x", .int)] [dtorOf .deinit, dtorOf .owned]) ==
  some (.duplicate "__deinit__")
#guard verdict (structWith [("x", .int)] [dtorOf .read, dtorOf .owned]) ==
  some (.invalidSelf "__deinit__")
#guard verdict (structWith [("x", .int)] [dtorOf .owned, dtorOf .read]) ==
  some (.invalidSelf "__deinit__")

-- The destructor's shape comes after the field names and before the field
-- types.
#guard verdict (structWith [("x", .struct "Unknown")] [dtorOf .read]) ==
  some (.invalidSelf "__deinit__")
#guard verdict (structWith [("x", .int), ("x", .int)] [dtorOf .read]) ==
  some (.duplicate "x")

/-- The program of the source whose lines are `ls`, run as the driver runs
it, or none when it is not read. -/
private def runSource (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 10000)
  | .error _ => none

-- A `__del__` is the destructor: it runs where the value is destroyed, and
-- a `self` that is not `deinit` is rejected.
#guard runSource ["struct A(Movable):", "    var x: Int", "    def __init__(out self, x: Int):",
  "        self.x = x", "    def __del__(deinit self):", "        print(9)", "def main():",
  "    var a = A(3)", "    print(a.x)", "    print(1)"] ==
  some (.finished ["3", "9", "1"])
#guard runSource ["struct A(Movable):", "    var x: Int", "    def __del__(self):", "        pass",
  "def main():", "    print(1)"] == some (.rejected ⟨"A", .invalidSelf "__deinit__"⟩)

end MojoGrimoireTest.Check.DeinitShape
