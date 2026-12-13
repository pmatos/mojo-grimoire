import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer

/-!
The order of free function overloads (#854). Pin the declaration that
fails as well as the error, including the internal index of an overload.
The corresponding sources are recorded under tests/conformance/order/.
-/

namespace MojoGrimoireTest.Check.OverloadOrder

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

private def rejection (ds : List String) : Option (Name × CheckError) :=
  match parse ("\n\n".intercalate ds ++ "\n") with
  | .error _ => none
  | .ok p => match checkProgram p with
    | .ok () => none
    | .error r => some (r.decl, r.error)

private def f := "def f() -> Int:\n    return 0"
private def good := "def f(i: Int) -> Int:\n    return i"
private def bad := "def f(i: Int) -> Int:\n    return True"
private def g := "def g() -> Int:\n    return zz"
private def x := "struct X:\n    var a: Nope"
private def s := "struct S:\n    var a: Int\n    var a: Bool"
private def lists := "def f(xs: List[X]) -> Int:\n    return 0"
private def main0 := "def main():\n    pass"

-- A later overload comes before the next function or struct, even
-- across main. Within the group each body precedes the next signature.
#guard rejection [f, g, bad, main0] == some ("f$1", .typeMismatch .int .bool)
#guard rejection [f, x, bad, main0] == some ("f$1", .typeMismatch .int .bool)
#guard rejection [f, g, good, main0, "def f(b: Bool) -> Int:\n    return True"] ==
  some ("f$2", .typeMismatch .int .bool)
#guard rejection [f, s, lists, x, main0] == some ("X", .unknownVariable "Nope")
#guard rejection [f, bad, lists, x, main0] == some ("f$1", .typeMismatch .int .bool)

private def call (args : String) := "def main():\n    print(f(" ++ args ++ "))\n    var b: Bool = 6"

-- Even the signature of an overload that cannot fit is resolved before
-- the arguments, but the body of a called function waits for its turn.
#guard rejection [call "", f, good, lists, x] == some ("main", .unknownVariable "Nope")
#guard rejection [call "1", f, good, lists, x] == some ("main", .unknownVariable "Nope")
#guard rejection [call "1, 1", f, good, lists, x] == some ("main", .unknownVariable "Nope")
#guard rejection [call "zz", f, good, lists, x] == some ("main", .unknownVariable "Nope")
#guard rejection ["def main():\n    var a = 1\n    print(f(a + 1))",
    good, "def f(var j: Int) -> Int:\n    return 0", lists, x] ==
  some ("main", .unknownVariable "Nope")
#guard rejection [call "", f, bad] == some ("main", .typeMismatch .bool .int)

-- An origin is resolved at the overload's turn, before a signature
-- between the declarations, but after a genuinely earlier error.
private def origin := "def f(mut a: Int) -> ref [a] Int:\n    return a"
private def other := "def g(x: Nope):\n    pass"

#guard rejection [f, other, origin, main0] == some ("f$1", .escapingReference "f$1")
#guard rejection [f, x, origin, main0] == some ("f$1", .escapingReference "f$1")
#guard rejection [other, f, origin, main0] == some ("g", .unknownVariable "Nope")
#guard rejection ["def f() -> Int:\n    return zz", other, origin, main0] ==
  some ("f", .unknownVariable "zz")
#guard rejection [call "zz", f, other, origin] == some ("main", .escapingReference "f$1")

-- Flow still visits g before the second f, even though its missing
-- return was collected after that of the second f.
#guard rejection [f, "def g() -> Int:\n    pass", "def f(i: Int) -> Int:\n    pass", main0] ==
  some ("g", .missingReturn "g")
#guard rejection [f, "def g() -> Int:\n    var b: Int\n    return b",
    "def f(i: Int) -> Int:\n    var n: Int\n    return n", main0] ==
  some ("g", .uninitializedUse (.var "b"))

-- A core program can record the functions in another order. Both the
-- declaration pass and lookup follow it, or fall back together (#458).
private def program (ds : List Decl) : Program :=
  { structs := [], funs := ["f", "g", "f$1"].map fun n => ⟨n, [], .noneType, [], none, false⟩,
    order := ds }

private def reversedOrder := program [.func 2, .func 1, .func 0]
#guard typeOrder reversedOrder == [.func 2, .func 0, .func 1]
#guard (namedFuns reversedOrder "f$1").map (·.name) == ["f$1", "f"]
private def incomplete := program [.func 2, .func 0]
#guard typeOrder incomplete == [.func 0, .func 2, .func 1]
#guard (namedFuns incomplete "f").map (·.name) == ["f", "f$1"]

end MojoGrimoireTest.Check.OverloadOrder
