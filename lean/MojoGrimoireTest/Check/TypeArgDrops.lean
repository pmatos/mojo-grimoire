import MojoGrimoire.Check.Subscript
import MojoGrimoire.Parse.Subset

/-!
The typing of an operand that elaboration has wrapped in releases (#38).
Elaboration wraps a list literal argument, and a call of `range`, in the
releases due after it. The typing of an operand (`typeArg`), the typing of
the own expressions of arguments (`ownArgs`) and the test for a string
(`holdsStr`) now look through those releases, so
they give what they give for the source operand. Before, a wrapped literal
with no type was typed in full, an `Array` instead of no type, a wrapped
typed literal's elements were checked against its type, and a wrapped
`range` call was typed as a call of an unknown function. The check of an
assignment through a struct's setter converts a literal to the type that
the getter gives, also under releases (`setterLiteral`, #1397).
-/

namespace MojoGrimoireTest.Check.TypeArgDrops

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

private def pDecl : StructDecl := ⟨"P", [("x", .int)], .none, true, none, none, [], [], false, []⟩

private def prog : Program := { structs := [pDecl], funs := [] }

private def binding (x : Name) (t : Ty) : VarState := ⟨x, t, .owned, [], [], [], [], []⟩

private def start : State :=
  { vars := [binding "p" (.struct "P"), binding "k" .int], live := true, stale := [], changes := .empty,
    phase := .type, resolved := resolvedInOrder prog }

private def drops (e : Expr) : Expr := .withDrops e [] [] [.var "k"]

/-- What a check gives from `start`, its state left out. -/
private def result {α : Type} (m : CheckM α) : Except CheckError α := (m.run start).map (·.1)

private def same {α : Type} [BEq α] (a b : Except CheckError α) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | .error x, .error y => x == y
  | _, _ => false

private def untyped : Expr := .list .unknown [.place (.field (.var "p") "x"), .int 2]
private def misfit : Expr := .list .unknown [.place (.var "p"), .int 2]
private def typed : Expr := .list (.list .int) [.place (.var "p")]
private def rangeCall : Expr := .call "range" [.place (.var "k")]

#guard same (result (typeArg prog untyped)) (.ok .unknown)
#guard same (result (typeArg prog (drops untyped))) (.ok .unknown)
#guard same (result (typeArg prog (drops misfit))) (result (typeArg prog misfit))
#guard same (result (ownArgs prog [drops typed])) (result (ownArgs prog [typed]))
#guard same (result (ownArgs prog [typed])) (.ok ())
#guard holdsStr (drops (.str "s"))
#guard same (result (typeArg prog (drops rangeCall))) (.ok (RangeType.mk .zero .int).ty)
#guard same (result (typeArg prog (drops (.binary .add rangeCall (.int 1)))))
  (.error (.missingMethod (RangeType.mk .zero .int).ty "__add__"))

-- A scalar initializer resolves a mixed literal the same way after
-- elaboration has attached the releases due after the argument.
private def scalarInit (arg : Expr) := result (typeArg prog (.method (.var "k") "__init__" [arg]))

private def mixed (e : Expr) : Expr := .list .unknown [rangeCall, e]

#guard same (scalarInit (mixed (.int 0))) (.error (.noMatchingMethod "__init__"))
#guard same (scalarInit (drops (mixed (.int 0)))) (scalarInit (mixed (.int 0)))
#guard same (scalarInit (drops (mixed (.place (.var "bad"))))) (.error (.unknownVariable "bad"))

/-- A struct whose getter gives an `Int` and whose setter takes a list. -/
private def boxProg : Program :=
  match parseSubset ("struct Box(Copyable):\n    var v: Int\n\n    def __init__(out self):\n" ++
      "        self.v = 0\n\n    def __getitem__(self, i: Int) -> Int:\n        return self.v\n\n" ++
      "    def __setitem__(mut self, i: Int, x: List[Int]):\n        self.v = len(x)\n\n" ++
      "def main():\n    pass\n") with
  | .ok p => { p with structs := pDecl :: p.structs }
  | .error _ => prog

private def boxStart : State :=
  { start with vars := binding "b" (.struct "Box") :: start.vars, resolved := resolvedInOrder boxProg }

private def setter (v : Expr) : Expr := .call (methodCallee "Box" "__setitem__") [.place (.var "b"), .int 0, v]

private def setterResult (v : Expr) : Except CheckError Unit := ((checkSetter boxProg (setter v)).run boxStart).map (·.1)

-- The elements convert to the getter's `Int`, which the setter's list does not take.
#guard same (setterResult untyped) (.error (.typeMismatch (.list .int) .int))
#guard same (setterResult (drops untyped)) (setterResult untyped)
-- An element that does not convert comes first.
#guard same (setterResult misfit) (.error (.typeMismatch .int (.struct "P")))
#guard same (setterResult (drops misfit)) (setterResult misfit)

end MojoGrimoireTest.Check.TypeArgDrops
