import MojoGrimoire.Check.Expr

/-!
The typing of an operand that elaboration has wrapped in releases (#38).
Elaboration wraps a list literal argument, and a call of `range`, in the
releases due after it. The typing of an operand (`typeArg`), the typing of
the own expressions of arguments (`ownArgs`) and the test for a string or a
call of `range` (`holdsStrOrRange`) now look through those releases, so
they give what they give for the source operand. Before, a wrapped literal
with no type was typed in full, an `Array` instead of no type, a wrapped
typed literal's elements were checked against its type, and a wrapped
`range` call was typed as a call of an unknown function.
-/

namespace MojoGrimoireTest.Check.TypeArgDrops

open MojoGrimoire.Core MojoGrimoire.Check

private def pDecl : StructDecl := ⟨"P", [("x", .int)], .none, true, none, none, [], [], false⟩

private def prog : Program := { structs := [pDecl], funs := [] }

private def binding (x : Name) (t : Ty) : VarState := ⟨x, t, .owned, [], [], [], [], []⟩

private def start : State :=
  { vars := [binding "p" (.struct "P"), binding "k" .int], live := true, stale := [], changes := [],
    phase := .type }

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
#guard holdsStrOrRange prog (drops rangeCall)
#guard same (result (typeArg prog (drops (.binary .add rangeCall (.int 1))))) (.ok .unknown)

end MojoGrimoireTest.Check.TypeArgDrops
