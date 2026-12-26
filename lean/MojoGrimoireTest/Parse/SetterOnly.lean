import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of a subscript of a struct that declares `__setitem__` but not
`__getitem__`: an assignment of it (#296,
`MojoGrimoire.Check.rejectSetterOnly`), and a read of it (#298,
`missingGetter`). Each verdict is the pinned compiler's for the program: "'T'
has '__setitem__' but no '__getitem__' method", reported once the subscript's
receiver is typed, before its index, the other operands and the value
assigned, and before the errors of a later pass. So is an attribute of a struct
that declares `__setattr__` but not `__getattr__` (#2047).
-/

namespace MojoGrimoireTest.Parse.SetterOnly

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- A struct `T` with a field `n` and a `__setitem__` but no
`__getitem__`, then `main`, whose body is `body`. -/
private def withSetter (body : List String) : String :=
  "\n".intercalate (["@fieldwise_init", "struct T(Copyable):", "    var n: Int",
    "    def __setitem__(mut self, i: Int, v: Int):", "        self.n = v", "def main():"] ++
    body.map ("    " ++ ·))

private def rejects (body : List String) (e : CheckError) : Bool :=
  match parse (withSetter body) with
  | .ok prog => run prog 100000 == .rejected ⟨"main", e⟩
  | .error _ => false

private def noGetter : CheckError := .missingMethod (.struct "T") "__getitem__"

#guard rejects ["var t = T(1)", "t[0] = 5"] noGetter
#guard rejects ["var t = T(1)", "t[0] += 1"] noGetter
-- Before the index, the value and a later pass's errors.
#guard rejects ["var t = T(1)", "t[nope] = 5"] noGetter
#guard rejects ["var t = T(1)", "t[T(2)] = 5"] noGetter
#guard rejects ["var t = T(1)", "t[0] = nope"] noGetter
#guard rejects ["var t = T(1)", "t[0] = T(2)"] noGetter
#guard rejects ["var t = T(1)", "t[nope] += 1"] noGetter
#guard rejects ["var t = T(1)", "var u = t^", "t[0] = 5"] noGetter
#guard rejects ["var t: T", "t[0] = 5"] noGetter
#guard rejects ["var ts: List[T] = [T(1)]", "ts[[1, 2]][0] = 5"] noGetter
-- Through a reference, and inside a place.
#guard rejects ["var t = T(1)", "ref r = t", "r[0] = 5"] noGetter
#guard rejects ["var ts: List[T] = [T(1)]", "ts[0][0] = 5"] noGetter
-- The receiver's own errors come first.
#guard rejects ["var ts: List[T] = [T(1)]", "ts[nope][0] = 5"] (.unknownVariable "nope")
-- An error of an earlier statement comes first.
#guard rejects ["var t = T(1)", "var b: Int = T(2)", "t[0] = 5"] (.typeMismatch .int (.struct "T"))

-- A read of the subscript, in each form, is the same error (#298).
#guard rejects ["var t = T(1)", "print(t[0])"] noGetter
#guard rejects ["var t = T(1)", "ref r = t[0]", "print(1)"] noGetter
#guard rejects ["var t = T(1)", "if t[0] == 1:", "    print(1)"] noGetter
#guard rejects ["var t = T(1)", "print(t[0] + nope)"] noGetter
#guard rejects ["var t = T(1)", "print(t[0], nope)"] noGetter
-- Before the index and after the receiver's own errors.
#guard rejects ["var t = T(1)", "print(t[True])"] noGetter
#guard rejects ["var t = T(1)", "print(t[nope])"] noGetter
#guard rejects ["var t = T(1)", "print(nope + t[0])"] (.unknownVariable "nope")
#guard rejects ["var ts: List[T] = [T(1)]", "print(ts[nope][0])"] (.unknownVariable "nope")
-- Before a later pass's errors.
#guard rejects ["var t = T(1)", "var u = t^", "print(t[0])"] noGetter
#guard rejects ["var t: T", "print(t[0])"] noGetter
#guard rejects ["var t = T(1)", "var i = 0", "var j = i^", "print(t[i])"] noGetter
-- An error of an earlier statement comes first.
#guard rejects ["var t = T(1)", "var b: Int = T(2)", "print(t[0])"] (.typeMismatch .int (.struct "T"))

/-- A program whose struct `T` has a `__setattr__` but no `__getattr__`, and whose `main` has the body `body`. -/
private def withAttribute (body : List String) : String :=
  "\n".intercalate (["@fieldwise_init", "struct T(Copyable):", "    var n: Int",
    "    def __setattr__(mut self, name: String, v: Int):", "        self.n = v", "def main():"] ++
    body.map ("    " ++ ·))

private def lacksAttribute (body : List String) : Bool :=
  match parse (withAttribute body) with
  | .ok prog => run prog 100000 == .rejected ⟨"main", .missingMethod (.struct "T") "__getattr__"⟩
  | .error _ => false

#guard lacksAttribute ["var t = T(1)", "t.x = 5"]
#guard lacksAttribute ["var t = T(1)", "t.x = nope"]
#guard lacksAttribute ["var t = T(1)", "t.x += 1"]
#guard lacksAttribute ["var t = T(1)", "print(t.x, nope)"]
#guard lacksAttribute ["var t = T(1)", "var u = t^", "t.x = 5"]
#guard lacksAttribute ["var t = T(1)", "print(t.x.y)"]

end MojoGrimoireTest.Parse.SetterOnly
