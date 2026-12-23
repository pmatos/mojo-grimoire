import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-! Operators on the structs of a program (#2047): which method an operator
calls when both operands declare one, when a method has overloads and when an
operand converts. Each outcome is the pinned compiler's. -/

namespace MojoGrimoireTest.Parse.OwnOperators

open MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

private def outcome (source : List String) : Option Outcome :=
  (parseSubset ("\n".intercalate source)).toOption.map (run · 100000)

/-- The struct `s` with one `Int` and the methods `ms`, each its signature
after `def ` and what it returns. -/
private def struct (s : String) (ms : List (String × String)) (traits : String := "Copyable") : List String :=
  ["@fieldwise_init", "struct " ++ s ++ "(" ++ traits ++ "):", "    var n: Int"] ++
    ms.flatMap fun (sig, e) => ["    def " ++ sig ++ ":", "        return " ++ e]

private def shows (e : String) : List String :=
  ["def main():", "    var a = A(1)", "    var b = B(2)", "    print(" ++ e ++ ")"]

private def finishes (source : List String) (lines : List String) : Bool :=
  outcome source == some (.finished lines)

private def rejects (source : List String) (p : CheckError → Bool) : Bool :=
  (outcome source).any fun
    | .rejected r => p r.error
    | _ => false

private def b : List String := struct "B" [("__radd__(self, o: A) -> String", "\"B.radd\"")]

-- The left method comes first, and the reflected one when it cannot take
-- the operand, is missing, or is one of several that fit equally well.
#guard finishes (struct "A" [("__add__(self, o: B) -> String", "\"A.add\"")] ++ b ++ shows "a + b") ["A.add"]
#guard finishes (struct "A" [("__add__(self, o: Int) -> String", "\"A.add\"")] ++ b ++ shows "a + b") ["B.radd"]
#guard finishes (struct "A" [] ++ b ++ shows "a + b") ["B.radd"]
-- A temporary is no `mut self`.
#guard finishes (struct "A" [("__add__(mut self, o: B) -> String", "\"A.add\"")] ++ b ++
  shows "a + b, A(1) + b") ["A.add B.radd"]
-- When neither fits, the error is the left one's.
#guard rejects (struct "A" [("__add__(self, o: Int) -> String", "\"\"")] ++ struct "B" [] ++ shows "a + b")
  (· matches .typeMismatch ..)
#guard rejects (struct "A" [] ++ struct "B" [] ++ shows "a @ b") (· matches .missingMethod _ "__matmul__")

-- Overloads: the best one, whichever is written first.
private def two : List (String × String) :=
  [("__matmul__(self, o: Int) -> String", "\"Int\""), ("__matmul__(self, o: B) -> String", "\"B\"")]
#guard finishes (struct "A" two ++ struct "B" [] ++ shows "a @ b, a @ 3") ["B Int"]
#guard rejects (struct "A" two ++ struct "B" [] ++ shows "a @ \"s\"") (· matches .noMatchingMethod ..)

-- A third parameter of `__pow__` takes its default.
#guard finishes (struct "A" [("__pow__(self, o: Int, m: Int = 7) -> Int", "self.n + o + m")] ++
  struct "B" [] ++ shows "a ** 2") ["10"]

-- `is` has no reflected form, and only `Identifiable` gives `is not`.
private def same : List (String × String) := [("__is__(self, o: Self) -> Bool", "self.n == o.n")]
#guard finishes (struct "A" same "Identifiable" ++ struct "B" [] ++ shows "a is a, a is not a") ["True False"]
#guard rejects (struct "A" same ++ struct "B" [] ++ shows "a is not a") (· matches .missingMethod ..)
#guard rejects (struct "A" [] "Identifiable" ++ struct "B" [] ++ shows "a.n") (· matches .traitConformance ..)

-- The operand of a method converts, and its receiver does not: with both
-- operands evaluated first.
private def conv : List String :=
  ["struct C(Movable):", "    var n: Int", "    @implicit", "    def __init__(out self, a: A):",
   "        print(\"convert\")", "        self.n = a.n",
   "    def __radd__(self, o: C) -> String:", "        return \"C.radd\"",
   "def make(n: Int) -> A:", "    print(\"make\", n)", "    return A(n)",
   "def other(n: Int) -> C:", "    print(\"other\", n)", "    return C(A(n))"]
#guard finishes (struct "A" [] ++ conv ++ ["def main():", "    print(make(1) + other(2))"])
  ["make 1", "other 2", "convert", "convert", "C.radd"]

-- In place: the method itself, among its overloads, and nothing else.
private def changes (e : String) : List String :=
  ["def main():", "    var a = A(1)", "    " ++ e, "    print(a.n)"]
private def adds : List String :=
  ["    def __iadd__(mut self, o: Int):", "        self.n += o",
   "    def __iadd__(mut self, o: String):", "        self.n += 100"]
#guard finishes (struct "A" [] ++ adds ++ changes "a += 2") ["3"]
#guard finishes (struct "A" [] ++ adds ++ changes "a += \"s\"") ["101"]
#guard rejects (struct "A" [("__add__(self, o: Int) -> A", "A(self.n + o)")] ++ changes "a += 2")
  (· matches .missingMethod _ "__iadd__")

-- In a trait's own method an operator calls the method of the value.
#guard finishes (["trait T:", "    def __add__(self, o: Int) -> Int:", "        ...",
  "    def twice(self) -> Int:", "        return (self + 1) + (self + 1)"] ++
  struct "A" [("__add__(self, o: Int) -> Int", "self.n + o")] "T" ++
  ["def main():", "    print(A(4).twice())"]) ["10"]

end MojoGrimoireTest.Parse.OwnOperators
