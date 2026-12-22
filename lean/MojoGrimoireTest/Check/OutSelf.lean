import MojoGrimoire.Check.Instantiate

/-!
The receiver of a method that declares it `out` other than `__init__`: the
body sees a `self` of type `None`, which nothing in it initializes, so a
field of it is no attribute, an assignment to it is a type error, and a
body that never touches it leaves it uninitialized (#447).
-/

namespace MojoGrimoireTest.Check.OutSelf

open MojoGrimoire.Core MojoGrimoire.Check

private def v (x : Name) : Place := .var x
private def fld (x f : Name) : Place := .field (.var x) f

private def verdict (p : Program) : Option CheckError :=
  match checkProgram p with
  | .ok () => none
  | .error r => some r.error

/-- `struct C(Copyable): var n: Int` with `def __init__(out self, n: Int)`. -/
private def copyInitDecl : StructDecl :=
  ⟨"C", [("n", .int)], .explicit, false,
    some ⟨"__init__", [⟨.out, "self", .struct "C"⟩, ⟨.read, "n", .int⟩], .noneType,
      [.assign (fld "self" "n") (.place (v "n"))], none, false⟩, none, [], [], false, [], false, [], false, [], []⟩

/-- `C` with `def __copyinit__(out self, other: Self)` of body `body`. -/
private def copyInit (body : List Stmt) : StructDecl :=
  { copyInitDecl with methods :=
      [⟨"__copyinit__", [⟨.out, "self", .struct "C"⟩, ⟨.read, "other", .struct "C"⟩],
        .noneType, body, none, false⟩] }

/-- `C` with `def __moveinit__(out self, deinit existing: Self)` of body `body`. -/
private def moveInit (body : List Stmt) : StructDecl :=
  { copyInitDecl with methods :=
      [⟨"__moveinit__", [⟨.out, "self", .struct "C"⟩, ⟨.deinit, "existing", .struct "C"⟩],
        .noneType, body, none, false⟩] }

/-- A program whose `main` copies `C(1)` into `d` and prints it. -/
private def copyMain : List Stmt := [.decl "c" (.struct "C") (some (.call "C" [.int 1])),
  .decl "d" (.struct "C") (some (.copy (v "c"))), .print [.place (fld "d" "n")]]

/-- A program whose `main` moves `C(1)` into `u` and prints it. -/
private def moveMain : List Stmt := [.decl "t" (.struct "C") (some (.call "C" [.int 1])),
  .decl "u" (.struct "C") (some (.transfer (v "t"))), .print [.place (fld "u" "n")]]

/-- `def report(): pass`, which returns nothing. -/
private def report : FunDecl := ⟨"report", [], .noneType, [], none, false⟩

/-- `C` with the method `m` of parameters `params` and body `body`. -/
private def method (params : List Param) (body : List Stmt) : Program :=
  { structs := [{ copyInitDecl with methods := [⟨"m", params, .noneType, body, none, false⟩] }],
    funs := [⟨"main", [], .noneType, [.print [.int 1]], none, false⟩] }

private def copying (body : List Stmt) : Program :=
  { structs := [copyInit body], funs := [⟨"main", [], .noneType, copyMain, none, false⟩] }

private def moving (body : List Stmt) : Program :=
  { structs := [moveInit body], funs := [⟨"main", [], .noneType, moveMain, none, false⟩] }

-- The compiler takes the self argument of an `out` method from the
-- parameter after it, so a method without one, or with one of another type,
-- is rejected at the declaration (#447).
#guard verdict (method [⟨.out, "self", .struct "C"⟩] []) == some (.invalidSelf "m")
#guard verdict (method [⟨.out, "self", .struct "C"⟩, ⟨.read, "x", .int⟩] []) ==
  some (.invalidSelf "m")
#guard verdict (method [⟨.out, "self", .struct "C"⟩, ⟨.read, "x", .struct "C"⟩,
    ⟨.read, "y", .int⟩] []) == some (.uninitializedUse (.var "self"))

-- At most one parameter of a method is `out`: an `out self` method takes
-- no later `out` parameter, while a method whose `self` is not `out` may
-- take one, its result, which starts as `paramState` gives it, not as the
-- `None`-typed receiver.
#guard verdict (method [⟨.out, "self", .struct "C"⟩, ⟨.read, "x", .struct "C"⟩,
    ⟨.out, "r", .int⟩] []) == some (.invalidConvention "m")
#guard verdict (method [⟨.read, "self", .struct "C"⟩, ⟨.out, "r", .int⟩]
    [.assign (v "r") (.int 5)]) == none

private def selfN : Place := fld "self" "n"
private def otherN : Place := fld "other" "n"

#guard verdict (copying [.assign selfN (.place otherN)]) ==
  some (.unknownAttribute "NoneType" "n")
#guard verdict (copying [.assign selfN (.place otherN), .ret (some (.int 5))]) ==
  some (.unknownAttribute "NoneType" "n")
#guard verdict ({ copying [.assign selfN (.place otherN),
    .ret (some (.call "report" []))] with
      funs := report :: (copying []).funs }) ==
  some (.unknownAttribute "NoneType" "n")
#guard verdict (copying [.print [.place otherN]]) ==
  some (.uninitializedUse (.var "self"))
#guard verdict (copying [.assign (v "self") (.place (v "other"))]) ==
  some (.typeMismatch .noneType (.struct "C"))
#guard verdict (moving [.assign selfN (.place (fld "existing" "n"))]) ==
  some (.unknownAttribute "NoneType" "n")
#guard verdict (moving [.assign selfN (.place (fld "existing" "n")), .ret (some (.int 5))]) ==
  some (.unknownAttribute "NoneType" "n")

end MojoGrimoireTest.Check.OutSelf
