import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a member used on the name of a struct of the program (#1037). A
member that the struct lacks is `unknownAttribute`, and `copy` is
`notCopyable`, before its indices, arguments and assigned value. A field
that the struct has is `unknownVariable`, since the compiler's error for it
has no class here. Each verdict is the pinned compiler's for the program,
probed on the nightly 1.3.0.dev2026111905, but where a comment says
otherwise.
-/

namespace MojoGrimoireTest.Parse.StructNameMembers

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`, as the driver does; a
syntax error, or a construct outside the subset, gives `none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- A struct `name`, `@fieldwise_init`, with the traits `traits`, a field
`x` and the further lines `more`. -/
private def struct (name traits : String) (more : List String := []) : List String :=
  ["@fieldwise_init", s!"struct {name}{traits}:", "    var x: Int"] ++ more

private def structs : List String :=
  struct "P" "(Copyable, Movable)" ["    def m(self) -> Int:", "        return self.x"] ++
  struct "N" "(Movable)" ++ struct "Sized" "" ++
  ["def g(a: Int):", "    pass"]

private def rejects (body : List String) (e : CheckError) (fn : String := "main") : Bool :=
  runLines (structs ++ ["def main():"] ++ body.map ("    " ++ ·)) == some (.rejected ⟨fn, e⟩)

private def lacksZz (body : List String) : Bool := rejects body (.unknownAttribute "P" "zz")

private def lacksCopy (body : List String) : Bool := rejects body (.notCopyable (.struct "N"))

private def hasX (body : List String) : Bool := rejects body (.unknownVariable "P")

-- A field read or assigned.
#guard ["P.zz = 1", "print(P.zz)", "P.zz", "_ = P.zz", "var a = P.zz", "var a: Int = P.zz",
    "P.zz += 1", "P.zz[0] = 1", "P.zz.y = 1", "P.zz.foo()", "print(P.zz.foo())", "ref a = P.zz",
    "var a = P.zz^", "print(-P.zz)", "print(P.zz == 1)", "print(len(P.zz))", "g(P.zz)",
    "var a = P(P.zz)", "var a = [P.zz]", "var a = List[Int](P.zz)", "P.zz + 1",
    "var a = P.zz.copy()"].all fun l => lacksZz [l]
#guard lacksZz ["if P.zz:", "    pass"]
#guard lacksZz ["while P.zz:", "    pass"]
#guard lacksZz ["var a = 1", "a = P.zz"]
#guard lacksZz ["var a = 1", "a += P.zz"]
-- A struct of the program that hides a name of the prelude (#891).
#guard rejects ["Sized.x = 1", "Sized.zz = 1"] (.unknownVariable "Sized")
#guard rejects ["Sized.zz = 1"] (.unknownAttribute "Sized" "zz")
#guard runLines (struct "Sized" "" ++ ["def main():", "    Sized.a = 1"]) ==
  some (.rejected ⟨"main", .unknownAttribute "Sized" "a"⟩)
-- A variable of the name hides the struct.
#guard rejects ["var P = 1", "print(P.zz)"] (.unknownAttribute "Int" "zz")

-- A call, and a subscript of a call.
#guard ["P.zz()", "print(P.zz())", "P.zz(yy)", "P.zz[yy] = 1"].all fun l => lacksZz [l]

-- The order: the member comes before its value, an index and later
-- arguments, and after an error that comes first in the source.
#guard ["P.zz = yy", "P.zz += yy", "print(P.zz, yy)"].all fun l => lacksZz [l]
#guard rejects ["print(yy + P.zz)"] (.unknownVariable "yy")
#guard rejects ["print(yy)", "P.zz = 1"] (.unknownVariable "yy")
#guard rejects ["var a = P(yy, P.ww)"] (.unknownVariable "yy")
#guard lacksZz ["var a: Int", "print(a)", "P.zz = 1"]
#guard lacksZz ["var a = 1", "var a = P.zz"]
#guard lacksZz ["if False:", "    P.zz = 1"]

-- A field that the struct has: the compiler's error, "cannot access
-- instance field 'x' without an instance of 'P'", has no class here.
#guard ["P.x = 1", "print(P.x)", "P.x += 1", "P.x[0] = 1", "P.x.y = 1", "P.x.foo()", "P.x()",
    "P.x(1)", "P.x(yy)", "var a = P.x.copy()"].all fun l => hasX [l]

-- A lacked `copy`: "'N' value has no attribute 'copy'", which is
-- `notCopyable`.
#guard ["var a = N.copy()", "print(N.copy())", "N.copy(1)", "N.copy(yy)", "_ = N.copy",
    "N.copy = 1", "print(N.copy.y)"].all fun l => lacksCopy [l]

/-- Whether `_ = P.name`, on a struct with the traits `traits` and the
further lines `more`, is `unknownAttribute`, or `notCopyable` for `copy`. -/
private def lacked (traits name : String) (more : List String := []) : Bool :=
  runLines (struct "P" traits more ++ ["def main():", s!"    _ = P.{name}"]) ==
    some (.rejected ⟨"main", lackedMember "P" name⟩)

-- The members that a struct has without declaring them. The compiler
-- accepts some of these programs, or rejects them with no class here; the
-- model rejects them as `unknownVariable`.
#guard ["__init__", "__deinit__", "__unsafe_is_trivially_deinitable", "__unsafe_is_trivially_movable"].all fun n =>
  !lacked "" n
#guard [("(Copyable)", ["copy", "__unsafe_is_trivially_copyable"]),
    ("(ImplicitlyCopyable)", ["copy", "__unsafe_is_trivially_copyable"]),
    ("(TrivialRegisterPassable)", ["copy", "__unsafe_is_trivially_copyable"]),
    ("(Equatable)", ["__eq__", "__ne__"]),
    ("(Comparable)", ["__eq__", "__ne__", "__le__", "__gt__", "__ge__"]),
    ("(KeyElement)", ["__eq__", "__ne__", "__hash__"]), ("(Hashable)", ["__hash__"]),
    ("(Identifiable)", ["__isnot__"]), ("(Writable)", ["write_to", "write_repr_to"]),
    ("(Writer)", ["write"])].all fun (traits, names) =>
  names.all fun n => !lacked traits n && lacked "" n
-- A declared method, under any of its overloads' names.
#guard !lacked "" "f" ["    def f(self):", "        pass", "    def f(self, a: Int):",
  "        pass"]
#guard !lacked "" "__init__" ["    def __init__(out self):", "        self.x = 0"]
-- `__del__`, the destructor's older name, is no member, even declared.
#guard lacked "" "__del__" ["    def __del__(deinit self):", "        pass"]

end MojoGrimoireTest.Parse.StructNameMembers
