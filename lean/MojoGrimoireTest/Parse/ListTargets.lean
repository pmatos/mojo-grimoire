import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run
import MojoGrimoire.Print.Source

/-!
Tests of list patterns left of `=` and in a `for`, of types with cases that
have parameters, and of patterns over values known when the program is built
(#1810). Each expected outcome is the compiler's (the pinned nightly);
`tests/sweep/list-targets/`, `generic-cases/` and `comptime-match/` record many
more.
-/

namespace MojoGrimoireTest.Parse.ListTargets

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The outcome of the program with the lines `ls`, or none if it is not read. -/
private def runs (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls ++ "\n") with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the program with the lines `ls` is rejected with. -/
private def rejection (ls : List String) : Option CheckError :=
  match parseSubset ("\n".intercalate ls ++ "\n") with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error (.rejected r) => some r.error
  | .error _ => none

/-- Whether the program with the lines `ls` prints to a text that reads as it. -/
private def printsBack (ls : List String) : Bool :=
  match parseRaw ("\n".intercalate ls ++ "\n") with
  | .ok prog => prog.printable && prog.roundTrips
  | .error _ => false

-- The parts take their elements, and `*` the rest.
#guard runs ["def main() raises:", "    var xs = [1, 2, 3, 4]", "    var [a, *b, c] = xs",
  "    print(a, len(b), b[1], c)", "    var ([d, _], e) = ([5, 6], 7)", "    print(d, e)",
  "    [a, *_] = [8, 9]", "    print(a)"] == some (.finished ["1 2 3 4", "5 7", "8"])

-- A place gets each element before the next is read.
#guard runs ["def main() raises:", "    var xs = [1, 2]", "    [xs[1], xs[0]] = xs",
  "    print(xs[0], xs[1])"] == some (.finished ["1 1"])

-- A wrong length raises, so the function must be able to.
#guard runs ["def main():", "    try:", "        var [a, b] = [1, 2, 3]", "        print(a, b)",
  "    except e:", "        print(e)"] ==
  some (.finished ["list pattern does not match value length"])
#guard (rejection ["def main():", "    var [a, b] = [1, 2]", "    print(a, b)"]).isSome

-- A case names a type with parameters by its name, with arguments or without.
#guard runs ["union B[T: Movable & Deinitable]:", "    case full(Self.T)", "    case empty()",
  "def main():", "    var b = B[Int].full(3)", "    match b:",
  "        case B[Int].empty(): print(\"none\")", "        case .full(x): print(x)"] ==
  some (.finished ["3"])

-- A pattern over constants chooses the code, and its names are constants.
#guard runs ["def f[a: Int, b: Int]():", "    comptime match (a, b):",
  "        case (1, k) | (k, 1) if k > 3: print(\"one\", k)", "        case (_, k): print(k)",
  "def main():", "    f[1, 5]()", "    f[6, 1]()", "    f[1, 2]()"] ==
  some (.finished ["one 5", "one 6", "2"])
#guard runs ["def f[n: Int]() -> Int:", "    comptime guard case 3 = n else:", "        return 0",
  "    return n", "def main():", "    print(f[2](), f[3]())"] == some (.finished ["0 3"])

-- A constant shares its name with no other declaration of its block.
#guard (rejection ["def main():", "    var k = 1", "    comptime k = 2", "    print(k)"]) matches
  some (.duplicate ..)
#guard runs ["def main():", "    comptime k = 1", "    if True:", "        comptime k = 2",
  "        print(k)", "    print(k)"] == some (.finished ["2", "1"])

-- The patterns print as they are written.
#guard printsBack ["def main() raises:", "    var [a, *b] = [1, 2, 3]", "    print(a, len(b))",
  "    [a, *_] = b", "    for ([c, _], d) in [([1, 2], 3)]:", "        print(c, d)"]
#guard printsBack ["def f[n: Int]():", "    comptime match n:", "        case 1 | 2:",
  "            print(1)", "        case k:", "            print(k)",
  "    comptime guard n > 1 else:", "        return", "    comptime if case 4 = n:",
  "        print(4)", "def main():", "    f[1]()"]

end MojoGrimoireTest.Parse.ListTargets
