import MojoGrimoire.Core.Source
import MojoGrimoire.Driver.Main

/-!
Range loops (#1029). Exercise the source path, including the distinction
between a rejection and an iterable outside the subset.
-/

namespace MojoGrimoireTest.Parse.ForRange

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def preamble : List String :=
  ["def bump(mut x: Int) -> Int:", "    x += 2", "    return x + 3",
    "def own(var n: Int):", "    n += 3", "    print(n)", "def main():"]

private def program (body : List String) : String :=
  "\n".intercalate (preamble ++ body.map ("    " ++ ·))

private def result (body : List String) (fuel := 10000) : Option Outcome :=
  (parseSubset (program body)).toOption.map (run · fuel)

private def prints (body out : List String) : Bool :=
  result body == some (.finished out)

private def rejects (body : List String) (kind : String) : Bool :=
  match result body with
  | some (.rejected r) => MojoGrimoire.Driver.CheckError.className r.error == kind
  | _ => false

private def outside (body : List String) (line : Nat) : Bool :=
  match parseSubset (program body) with
  | .error (.outside o) => o.line == line + preamble.length
  | _ => false

-- Both signs, empty and singleton ranges, and the discard binder.
#guard prints ["for i in range(-1): print(i)", "for i in range(3, 0): print(i)",
  "for i in range(3, 6, 0): print(i)", "for _ in range(3, 4): print(9)",
  "for i in range([4], -2, -2): print(i)"] ["9", "4", "2", "0"]

#guard prints ["for k in range(2): print(k)", "    ; print(k)"] ["0", "0", "1", "1"]

-- A loop can stop at once even if visiting the whole range would exhaust fuel.
#guard prints ["for i in range(-9223372036854775808, 9223372036854775807):",
  "    print(i)", "    break"] ["-9223372036854775808"]
#guard result ["print(8)", "for _ in range(9223372036854775807): pass"] 100 ==
  some (.failed .outOfFuel ["8"])
#guard prints ["for i in range(9223372036854775805, 9223372036854775807, 3): print(i)",
  "for i in range(3, -9223372036854775808, -9223372036854775808): print(i)"]
  ["9223372036854775805", "3", "-9223372036854775805"]

-- Read a place after the later arguments, and snapshot all bounds once.
#guard prints ["var n = 0", "for i in range(n, bump(n)):", "    n += 1",
  "    print(i, n)"] ["2 3", "3 4", "4 5"]
#guard prints ["var i = 3", "for i in range(i):", "    for i in range(i): print(i)",
  "    print(10 + i)", "print(i)"] ["10", "0", "11", "0", "1", "12", "3"]
#guard rejects ["for i in range(0): pass", "print(i)"] "unknownVariable"
#guard rejects ["for i in range(i): pass"] "unknownVariable"
#guard rejects ["for i in range(1):", "    var i = 3"] "duplicate"

-- The counter cannot be changed directly. Its own aliases are mutable.
#guard rejects ["for i in range(1): i = 2"] "immutablePlace"
#guard rejects ["for i in range(1): i += 1"] "immutablePlace"
#guard rejects ["for i in range(1): i[0] = 2"] "immutablePlace"
#guard rejects ["for i in range(1): print(bump(i))"] "immutablePlace"
#guard rejects ["for i in range(1):", "    ref a = i[0]", "    print(a)"] "escapingReference"
#guard prints ["for i in range(2):", "    own(i^)", "    print(i^, i)",
  "    ref a = i^", "    ref b = a", "    b += 10", "    print(a, i)"]
  ["3", "0 0", "10 10", "4", "1 1", "11 11"]

-- The body is checked even when empty, and is never assumed to run.
#guard rejects ["var n: Int", "for i in range(0): print(n)"] "uninitializedUse"
#guard rejects ["var n: Int", "for i in range(1): n = i", "print(n)"] "uninitializedUse"
#guard rejects ["var n: Bool", "for i in range(n): print(i)"] "uninitializedUse"
#guard rejects ["for i in range(): print(i)"] "noMatchingInit"
#guard rejects ["for i in range(1, 2, 3, 4): print(i)"] "noMatchingInit"
#guard rejects ["for i in range(3, True): print(i)"] "noMatchingInit"
#guard rejects ["for i in range([2, 3]): print(i)"] "noMatchingInit"
#guard rejects ["for i in range([True, False]): print(i)"] "noMatchingInit"
#guard rejects ["for i in range(True): print(i)"] "violatedConstraint"
#guard rejects ["for i in range([True], 2): print(i)"] "violatedConstraint"
#guard rejects ["for i in range(False, True): print(i)"] "violatedConstraint"
#guard rejects ["var n = 3", "for i in range(True, n): print(i)"] "noMatchingInit"

-- A typed list is not an open list literal. A Boolean range binds its
-- own element type before the numeric constraint is instantiated.
#guard rejects ["for i in range(True, List[Int]()): pass"] "noMatchingInit"
#guard rejects ["for i in range(True):", "    var x: Bool = i"] "violatedConstraint"
#guard rejects ["for i in range(True):", "    var x: Int = i"] "typeMismatch"
#guard rejects ["for i in range([False, True]):", "    var x: Int = i"] "typeMismatch"

-- Hand-built source programs may request an element without testing first.
private def exhausted : Program :=
  { structs := [], funs := [⟨"main", [], .noneType, [
      .decl "c" (RangeType.mk .zero .int).ty (some (.call "range" [.int 0])),
      .expr (.call rangeNext [.place (.var "c")])], none, false⟩] }

#guard (SourceProgram.ofCore? exhausted).isSome
#guard run exhausted 1000 == .failed .indexOutOfBounds []

-- Outside diagnostics point at the source line despite the implicit binding.
#guard prints ["var xs: List[Int] = [1, 2]", "for k in xs: print(k)"] ["1", "2"]
#guard outside ["for i in range(1):", "    for j in \"ab\": print(j)"] 2
#guard prints ["for i in range(1): print(i)", "var n = len(range(2))", "print(n)"] ["0", "2"]
#guard outside ["for i in range(1): print(i)", "var n = reversed(range(2))"] 2
#guard outside ["var range = 1", "for i in range(3): print(i)"] 2
#guard outside ["for range in range(3):", "    for j in range(2): print(j)"] 2
#guard rejects ["for k in range(range(3)): print(k)"] "noMatchingInit"
#guard outside ["for k in range(1):", "    var values: List[Int] = [1]",
  "    print(values.try_index(k))"] 3
#guard outside ["for i in range(2): print(i)", "var n = reversed(range(1))"] 2
#guard outside ["for i in range(1):", "    \"ignored\"", "var n = reversed(range(1))"] 3

-- A function bearing the name of the builtin supplies another iterable.
#guard match parseSubset ("def range(n: Int) -> List[Int]: return [n]\n" ++
    program ["for n in range(2): print(n)"]) with
  | .ok p => run p 10000 == .finished ["2"]
  | _ => false

-- A field of a call returning a value remains outside the subset (#206).
#guard match parseSubset ("@fieldwise_init\nstruct Token(Movable):\n    var n: Int\n" ++
    program ["for i in range(Token(2).n): print(i)"]) with
  | .error (.outside o) => o.message == "a field, element or method of a call that returns a value"
  | _ => false

end MojoGrimoireTest.Parse.ForRange
