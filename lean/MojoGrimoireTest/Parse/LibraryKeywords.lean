import MojoGrimoire.Parse.LibraryKeywords

/-!
Tests of the binding of keywords in calls of the standard library (#1740).
The probes of `tests/sweep/keywords/` check the names; these check which
calls the model leaves out.
-/

namespace MojoGrimoireTest.Parse.LibraryKeywords

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The call of the String method `m` with the integers `1, 2, …` given by the
names `names`. -/
private def text (m : Name) (names : List (Option Name)) (turned := false) :
    Option (Name × List Expr) :=
  bindLibrary (textParameters false m) m names ((List.range names.length).map fun (i : Nat) => .int (i + 1))
    fun _ => turned

#guard text "replace" [some "new", some "old"] == some ("replace", [.int 2, .int 1])
#guard text "startswith" [some "prefix"] == some ("startswith", [.int 1])
#guard text "startswith" [some "start", some "prefix"] == some ("startswith", [.int 2, .int 1])
#guard text "replace" [some "old"] == some (misboundCallee (.missing "new"), [.int 1])
#guard text "startswith" [none, some "x"] == some (misboundCallee (.unexpected "x"), [.int 1, .int 2])
-- Of several forms none is named.
#guard text "__eq__" [some "x"] == some (noMatchName "__eq__", [.int 1])
-- Effects out of the order of the parameters, and an unknown method.
#guard text "replace" [some "new", some "old"] (turned := true) == none
#guard text "nosuch" [some "keepends"] == none
#guard text "splitlines" [some "keepends"] == some ("splitlines", [.int 1])

-- A parameter that is left out stands before one that is given.
#guard leading [some 0, none, some 1] == none
#guard leading [some 1, some 0, none] == some [1, 0]

-- `flush` must be a literal.
#guard (bindText "print" [none, some "flush"] [.int 1, .bool true]).map (·.2.length) == some 2
#guard bindText "print" [some "flush"] [.place (.var "b")] == none
#guard bindText "print" [some "x"] [.int 1] == some (misboundCallee (.unexpected "x"), [.int 1])
#guard bindText "String" [some "flush"] [.bool true] == some (noMatchName "String", [.bool true])

end MojoGrimoireTest.Parse.LibraryKeywords
