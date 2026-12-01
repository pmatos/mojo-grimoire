import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of a field called as a method, `p.f(…)` (#196). The compiler finds
the field, types the arguments, and calls the field's `__call__`: a type
that lacks it is `missingMethod` of `__call__`, once the arguments are
typed, and a struct that declares it runs it on the place `p.f`. Each
verdict is the pinned compiler's for the program, probed on the nightly
1.3.0.dev2026111905.
-/

namespace MojoGrimoireTest.Parse.CalledFields

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`, as the driver does; a
syntax error, or a construct outside the subset, gives `none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- A struct `T` with the field `n` and the members `ms`, a struct `S`
whose field `x` has the type `ty`, and its field `t` a `T`, then the
lines `rest`. -/
private def withST (ty : String) (ms : List String) (rest : List String) : List String :=
  ["@fieldwise_init", "struct T(Movable):", "    var n: Int"] ++ ms.map ("    " ++ ·) ++
    ["@fieldwise_init", "struct S(Movable):", s!"    var x: {ty}", "    var t: T"] ++ rest

/-- The lines of `main`, whose body is `body`. -/
private def mainOf (body : List String) : List String :=
  ["def main():"] ++ body.map ("    " ++ ·)

/-- Whether the function `fn` of the program `rest`, beside `withST`'s
structs, is rejected with the error `e`. -/
private def rejectsIn (rest : List String) (e : CheckError) (ty : String := "Int")
    (ms : List String := []) (fn : String := "main") : Bool :=
  runLines (withST ty ms rest) == some (.rejected ⟨fn, e⟩)

private def rejects (ty : String) (body : List String) (e : CheckError)
    (ms : List String := []) : Bool :=
  rejectsIn (mainOf body) e ty ms

private def prints (ms body out : List String) : Bool :=
  runLines (withST "Int" ms (mainOf body)) == some (.finished out)

-- A field of each type lacks `__call__`, a struct with no `__call__` too.
#guard rejects "Int" ["var s = S(1, T(2))", "print(s.x())"] (.missingMethod .int "__call__")
#guard rejects "Bool" ["var s = S(True, T(2))", "s.x()"] (.missingMethod .bool "__call__")
#guard rejects "List[Int]" ["var s = S([1], T(2))", "print(s.x(2))"]
  (.missingMethod (.list .int) "__call__")
#guard rejects "Array[Int, 2]" ["var s = S([1, 2], T(2))", "print(s.x())"]
  (.missingMethod (.array .int 2) "__call__")
#guard rejects "Int" ["var s = S(1, T(2))", "print(s.t(1))"] (.missingMethod (.struct "T") "__call__")
-- A nested field.
#guard rejects "Int" ["var s = S(1, T(2))", "print(s.t.n(1, 2))"] (.missingMethod .int "__call__")
-- An argument's own error comes first; its flow errors, and the
-- receiver's, come after.
#guard rejects "Int" ["var s = S(1, T(2))", "print(s.x(True + [1]))"]
  (.missingMethod .bool "__add__")
#guard rejects "Int" ["var s = S(1, T(2))", "print(s.x(nope))"] (.unknownVariable "nope")
#guard rejects "Int" ["var s = S(1, T(2))", "var k: Int", "print(s.x(k))"]
  (.missingMethod .int "__call__")
#guard rejects "Int" ["var s: S", "print(s.x(1))"] (.missingMethod .int "__call__")
-- It is reported before the operation around it, and in a `ref` binding.
#guard rejects "Int" ["var s = S(1, T(2))", "print(s.x(1) + True)"] (.missingMethod .int "__call__")
#guard rejects "Int" ["var s = S(1, T(2))", "ref r = s.x()", "print(r)"]
  (.missingMethod .int "__call__")
-- A method of the field's value is still a method, and a name that is
-- neither a field nor a method an unknown attribute.
#guard rejects "Int" ["var s = S(1, T(2))", "print(s.x.foo())"] (.unknownAttribute "Int" "foo")
#guard rejects "Int" ["var s = S(1, T(2))", "print(s.y(nope))"] (.unknownAttribute "S" "y")
#guard prints ["def get(self) -> Int:", "    return self.n"]
  ["var s = S(1, T(4))", "print(s.t.get())"] ["4"]

-- A field whose struct declares `__call__` calls it on the place `p.f`.
private def call : List String := ["def __call__(self, k: Int) -> Int:", "    return self.n + k"]
#guard prints call ["var s = S(1, T(4))", "print(s.t(3))"] ["7"]
#guard prints call ["var s = S(1, T(4))", "print(s.t(s.t.n) + s.t(1))"] ["13"]
#guard prints ["def __call__(mut self, k: Int):", "    self.n += k"]
  ["var s = S(1, T(4))", "s.t(3)", "s.t(2)", "print(s.t.n)"] ["9"]
#guard rejects "Int" ["var s = S(1, T(4))", "print(s.t(True))"] (.typeMismatch .int .bool) call
#guard rejects "Int" ["var s = S(1, T(4))", "print(s.t(1, 2))"]
  (.arityMismatch "T.__call__" 2 3) call
#guard rejectsIn (["def g(s: S):", "    s.t(3)"] ++ mainOf ["g(S(1, T(4)))"])
  (.immutablePlace (.field (.var "s") "t")) (ms := ["def __call__(mut self, k: Int):", "    self.n += k"])
  (fn := "g")

-- `p.copy()` calls a field `copy` of a `Movable` struct.
private def copyField (ty : String) (ms body : List String) : List String :=
  ["@fieldwise_init", "struct T(Movable):", "    var n: Int"] ++ ms.map ("    " ++ ·) ++
    ["@fieldwise_init", "struct C(Movable):", s!"    var copy: {ty}"] ++ mainOf body
#guard runLines (copyField "Int" [] ["var c = C(1)", "print(c.copy())"]) ==
  some (.rejected ⟨"main", .missingMethod .int "__call__"⟩)
#guard runLines (copyField "Int" [] ["var c: C", "print(c.copy())"]) ==
  some (.rejected ⟨"main", .missingMethod .int "__call__"⟩)
#guard runLines (copyField "T" ["def __call__(self) -> Int:", "    return self.n + 1"]
  ["var c = C(T(1))", "print(c.copy())"]) == some (.finished ["2"])

end MojoGrimoireTest.Parse.CalledFields
