import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Parse.Infer

/-!
Tests of a later free function of the name of an earlier one, a second
`main` included (#852). Mojo checks it where the first of its name stands,
once the first one's body is checked and before any later declaration:
its signature, then a redefinition, or for a second `main` that takes
anything but `out` parameters its shape, `noMain`, whichever `main` comes
first. Each program was probed on the pinned compiler; the recorded
ones are under `tests/sweep/main852/` and `tests/conformance/order/`.
-/

namespace MojoGrimoireTest.Check.SecondMain

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The rejection of the source `src`, or `none` when the parser or the
checker accepts it. -/
private def rejection (src : String) : Option (Name × CheckError) :=
  match parse src with
  | .error _ => none
  | .ok p => match checkProgram p with
    | .ok () => none
    | .error r => some (r.decl, r.error)

/-- The source of the declarations `ds`, one after the other. -/
private def source (ds : List String) : String := "\n\n".intercalate ds

private def main0 : String := "def main():\n    print(1)\n"
private def mainX : String := "def main(x: Int):\n    print(x)\n"

-- A second `main` with a parameter has the shape error, either way round.
#guard rejection (source [main0, mainX]) == some ("main", .noMain)
#guard rejection (source [mainX, main0]) == some ("main", .noMain)
#guard rejection (source [main0, "def main(var x: Int):\n    print(x)\n"]) == some ("main", .noMain)
#guard rejection (source [main0, "def main(x: Int) -> Int:\n    return x\n"]) == some ("main", .noMain)
-- One that takes nothing, or only an `out` parameter, is a redefinition.
#guard rejection (source [main0, "def main():\n    print(2)\n"]) == some ("", .duplicate "main")
#guard rejection (source [main0, "def main() -> Int:\n    return 1\n"]) == some ("", .duplicate "main")
#guard rejection (source [main0, "def main(out r: Int):\n    r = 1\n"]) == some ("", .duplicate "main")
-- Its signature comes first: an unknown type, a repeated parameter.
#guard rejection (source [main0, "def main(x: Nope):\n    print(1)\n"]) ==
  some ("main", .unknownVariable "Nope")
#guard rejection (source [main0, "def main() -> Nope:\n    pass\n"]) ==
  some ("main", .unknownVariable "Nope")
#guard rejection (source [main0, "def main(x: Int, x: Int):\n    print(x)\n"]) ==
  some ("main", .duplicate "x")
#guard rejection (source [main0, "def main(x: Int) -> Nope:\n    return x\n"]) ==
  some ("main", .unknownVariable "Nope")
-- The struct that a list in its signature reaches is resolved there.
#guard rejection (source [main0, "def main(x: List[S]):\n    pass\n", "struct S:\n    var a: Nope\n"]) ==
  some ("S", .unknownVariable "Nope")
-- It comes after the first `main`'s body.
#guard rejection (source ["def main():\n    print(zz)\n", mainX]) == some ("main", .unknownVariable "zz")
#guard rejection (source ["def main():\n    print(zz)\n", "def main(x: Nope):\n    pass\n"]) ==
  some ("main", .unknownVariable "zz")
-- And before every declaration between the two.
#guard rejection (source [main0, "def f(x: Nope):\n    pass\n", mainX]) == some ("main", .noMain)
#guard rejection (source [main0, "def f(x: Nope):\n    pass\n", "def main():\n    pass\n"]) ==
  some ("", .duplicate "main")
#guard rejection (source [main0, "def f():\n    print(zz)\n", mainX]) == some ("main", .noMain)
#guard rejection (source [main0, "struct S:\n    var a: Nope\n", mainX]) == some ("main", .noMain)
#guard rejection (source [main0, "struct S:\n    var a: Nope\n", "def main():\n    pass\n"]) ==
  some ("", .duplicate "main")
-- A third `main` comes after the second.
#guard rejection (source [main0, mainX, main0]) == some ("main", .noMain)
#guard rejection (source [main0, "def main(mut x: Int):\n    pass\n", "def main(x: Nope):\n    pass\n"]) ==
  some ("main", .noMain)
#guard rejection (source [main0, main0, "def main(y: Nope):\n    pass\n"]) == some ("", .duplicate "main")
-- A declaration before the first `main` comes first.
#guard rejection (source ["def f(x: Nope):\n    pass\n", main0, mainX]) == some ("f", .unknownVariable "Nope")

private def f0 : String := "def f():\n    pass\n"

-- Any other name's redefinition comes where the first of its name stands,
-- after that one's body, before the declarations between the two.
#guard rejection (source [f0, main0, f0, mainX]) == some ("", .duplicate "f")
#guard rejection (source [f0, main0, mainX, f0]) == some ("", .duplicate "f")
#guard rejection (source ["def f(x: Int):\n    pass\n", main0, "def f(y: Int):\n    pass\n", mainX]) ==
  some ("", .duplicate "f")
#guard rejection (source [f0, "struct S:\n    var x: Nope\n", f0, main0]) == some ("", .duplicate "f")
#guard rejection (source [f0, "def main():\n    var b: Bool = 1\n", f0]) == some ("", .duplicate "f")
#guard rejection (source ["def f():\n    var a = zz\n", "def g():\n    pass\n", f0, main0]) ==
  some ("f", .unknownVariable "zz")
-- Its signature comes before the redefinition.
#guard rejection (source [f0, main0, "def f(x: Nope):\n    pass\n", f0]) == some ("f", .unknownVariable "Nope")

-- An unknown result prevents overload resolution even when the call
-- would select the declaration whose result is known (#960).
private def intResult := "def f(x: Int) -> Int:\n    return 1\n"

#guard rejection (source [intResult, "def f(var x: Int) -> Nope:\n    return 2\n", main0]) ==
  some ("f", .unknownVariable "Nope")
#guard rejection (source ["def main():\n    print(f(1))\n", intResult,
    "def f(x: Bool) -> Nope:\n    return 2\n"]) == some ("f", .unknownVariable "Nope")

end MojoGrimoireTest.Check.SecondMain
