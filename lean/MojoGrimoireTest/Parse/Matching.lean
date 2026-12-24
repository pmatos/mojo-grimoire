import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of `match` and the other statements with patterns, of `enum` and of
`union` (#1810). Each expected outcome is the compiler's (the pinned
nightly); `tests/sweep/match/` and the folders beside it record many more.
-/

namespace MojoGrimoireTest.Parse.Matching

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- The declarations before `main`: `T` prints its copies and its death. -/
private def pre : List String :=
  ["struct T(ImplicitlyCopyable):",
   "    var n: Int",
   "    def __init__(out self, n: Int):",
   "        self.n = n",
   "    def __init__(out self, *, copy: Self):",
   "        print(\"copy\", copy.n)",
   "        self.n = copy.n + 100",
   "    def __deinit__(deinit self):",
   "        print(\"del\", self.n)",
   "@fieldwise_init",
   "struct P:",
   "    var t: T",
   "    var u: T",
   "enum K:",
   "    case a",
   "    case b",
   "union U:",
   "    case one(T)",
   "    case two(T, T)",
   "    case nil()",
   "def flag(b: Bool) -> Bool:",
   "    print(\"flag\", b)",
   "    return b"]

/-- The program of `pre` and a `main` whose body is `body`. -/
private def program (body : List String) : Except ReadError Program :=
  parseSubset ("\n".intercalate (pre ++ "def main():" :: body.map ("    " ++ ·)))

/-- Runs the program of `body`; a syntax error gives `none`. -/
private def runMain (body : List String) : Option Outcome :=
  match program body with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for the program of `body`. -/
private def rejection (body : List String) : Option CheckError :=
  match program body with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

-- The first case that matches runs, and a false `if` goes on with those below.
#guard runMain ["for i in range(4):", "    match i:",
    "        case 1 if flag(False): print(\"a\")", "        case 1 | 2: print(\"b\", i)",
    "        case k: print(\"k\", k)"] ==
  some (.finished ["k 0", "flag False", "b 1", "b 2", "k 3"])
#guard runMain ["match (1, 2):", "    case (x, 3): print(\"a\", x)",
    "    case (var x, y) if x < y: print(\"b\", x, y)", "    case _: print(\"c\")"] ==
  some (.finished ["b 1 2"])

-- The value after `==` is made when its test is reached.
#guard runMain ["match (1, True):", "    case (2, == (flag(True))): print(\"a\")",
    "    case (1, == (flag(True))): print(\"b\")", "    case _: print(\"c\")"] ==
  some (.finished ["flag True", "b"])

-- A bare name is the part itself: it cannot change it, and `ref` can.
#guard rejection ["var x = 3", "match x:", "    case a: a = 4"]
  matches some (.immutablePlace ..)
#guard runMain ["var x = (3, 4)", "match x:", "    case (ref a, b):", "        a = b + 1",
    "        print(a, b)", "print(x[0])"] ==
  some (.finished ["5 4", "5"])

-- `var` copies a part of a variable, and takes one of a new value.
#guard runMain ["var p = P(T(1), T(2))", "match p:", "    case P(t=var a): print(\"a\", a.n)",
    "print(\"end\", p.u.n)"] ==
  some (.finished ["copy 1", "a 101", "del 101", "end 2", "del 1", "del 2"])
#guard runMain ["match P(T(1), T(2)):", "    case P(t=var a): print(\"a\", a.n)",
    "print(\"end\")"] ==
  some (.finished ["del 2", "a 1", "del 1", "end"])
#guard runMain ["match P(T(1), T(2)):", "    case P(t=var a, u=b): print(\"a\", a.n, b.n)",
    "print(\"end\")"] ==
  some (.finished ["copy 1", "a 101 2", "del 101", "del 1", "del 2", "end"])

-- The value given as `x^` is gone only after a case that takes it apart.
#guard rejection ["var u = U.one(T(1))", "match u^:", "    case .one(var a): print(a.n)",
    "    case _: pass", "match u:", "    case .nil(): pass", "    case _: pass"]
  matches some (.uninitializedUse ..)
#guard runMain ["var u = U.nil()", "match u^:", "    case .one(var a): print(a.n)",
    "    case _: print(\"other\")"] ==
  some (.finished ["other"])

-- Cases that ask for the same part share the test, which decides when a value dies.
#guard runMain ["var t = T(1)", "match flag(False):", "    case True: print(\"a\", t.n)",
    "    case False: print(\"b\")", "print(\"end\")"] ==
  some (.finished ["flag False", "del 1", "b", "end"])

-- The parts of a list, with a view of those between.
#guard runMain ["match [1, 2, 3, 4]:", "    case [a, *m, b]: print(a, len(m), m[1], b)",
    "    case _: print(\"no\")"] ==
  some (.finished ["1 2 3 4"])
#guard runMain ["match [1]:", "    case [a, *_, b]: print(a, b)",
    "    case [a]: print(\"one\", a)", "    case _: print(\"no\")"] ==
  some (.finished ["one 1"])

-- `if case`, `while case` and `guard`.
#guard runMain ["var o: Optional[Int] = 3", "while case .some(x) = o:", "    print(x)",
    "    o = None", "if case .some(y) = o: print(y)", "elif case .none = o: print(\"none\")",
    "for i in range(3):", "    guard case 1 = i else: continue", "    guard i > 0 else:",
    "        break", "    print(\"i\", i)"] ==
  some (.finished ["3", "none", "i 1"])
#guard rejection ["guard flag(True) else: print(\"a\")", "print(\"b\")"]
  matches some (.guardFallsThrough ..)

-- Cases that cover every value give a variable a value.
#guard runMain ["var n: Int", "match (K.a, True):", "    case (.a, True): n = 1",
    "    case (.a, _): n = 2", "    case (.b, _): n = 3", "print(n, K.a == .b)"] ==
  some (.finished ["1 False"])
#guard rejection ["var n: Int", "match (K.a, True):", "    case (.a, True): n = 1",
    "    case (.b, _): n = 3", "print(n)"]
  matches some (.uninitializedUse ..)

-- Patterns that are none, that fit no value, and cases with no type.
#guard rejection ["match 1:", "    case 1 + 1: pass", "    case _: pass"]
  matches some (.invalidPattern ..)
#guard rejection ["match (1, 2):", "    case (a, b, c): pass"]
  matches some (.invalidPattern ..)
#guard rejection ["match (1, 2):", "    case (a, 1) | (1, b): pass", "    case _: pass"]
  matches some (.invalidPattern ..)
#guard rejection ["match U.nil():", "    case .three(): pass", "    case _: pass"]
  matches some (.unknownAttribute ..)
#guard rejection ["var k = .a", "print(1)"]
  matches some (.caseWithoutType ..)
#guard rejection ["match (1, 2):", "    case (a, a): print(a)"]
  matches some (.duplicate ..)

-- The `else` of a `guard` on a line of its own, and the docstring of a case.
#guard runMain ["var o: Optional[Int] = 3", "for i in range(2):", "    guard case .some(x) = o",
    "    else: break", "    print(i, x)", "    o = None"] ==
  some (.finished ["0 3"])

/-- What a program with the lines `ls` before its `main` prints, or the line
of its syntax error. -/
private def around (ls : List String) : Option Outcome ⊕ Nat :=
  match parseSubset ("\n".intercalate (ls ++ ["def main():", "    print(1)"])) with
  | .ok prog => .inl (some (run prog 100000))
  | .error (.syntax e) => .inr e.line
  | .error _ => .inl none

#guard around ["enum E:", "    case a", "    \"\"\"Doc.\"\"\"", "    case b"] == .inl (some (.finished ["1"]))
#guard around ["enum", "    E:", "    case a"] == .inr 2
#guard around ["enum E:", "    case a", "    case if"] == .inr 3
#guard around ["struct S:", "    var a: Nope", "    case b"] == .inr 3
#guard around ["def f():", "    match 1:", "    print(1)"] == .inr 2
#guard around ["def f():", "    match 1:", "        print(1)", "        case _: pass"] == .inr 2

end MojoGrimoireTest.Parse.Matching
