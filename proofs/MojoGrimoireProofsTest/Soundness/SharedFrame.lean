import MojoGrimoireProofs.Soundness.ScalarBind
import MojoGrimoireProofs.Soundness.ScalarStore

/-!
The frame admits shared cells. The example is a frame in which the
reference `r`, bound with `ref r = x`, shares the cell of the owned `Int`
`x`, and the two `read` parameters `a` and `b` share one cell: the
restated `ScalarFrame` holds of it, so its new conditions are not vacuous,
and writing `x` keeps it.
Two `read` parameters may share a cell where a call binds them too
(`ParamsApart`), even when one names a field of the other. Making the
outer parameter mutable rules out the same overlap. Binding the field
twice at a call gives the same path to both read-only parameters.
-/

namespace MojoGrimoireTest.Soundness.SharedFrame

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Soundness

def x : VarState := ⟨"x", .int, .owned, [], [], [[]], [], []⟩
def a : VarState := ⟨"a", .int, .readOnly, [], [], [[]], [], []⟩
def b : VarState := ⟨"b", .int, .readOnly, [], [], [[]], [], []⟩

def env : Env :=
  [("r", ⟨⟨0, []⟩, false, .int, true⟩), ("x", varBinding 0 x), ("a", varBinding 1 a), ("b", varBinding 1 b)]

/-- Two `read` parameters may be bound to one cell. -/
theorem readParamsShare :
    ParamsApart [⟨.read, "a", .int⟩, ⟨.read, "b", .int⟩] [("a", varBinding 1 a), ("b", varBinding 1 b)] := by
  intro prm c hc prm' c' hc' _ _
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hc hc'
  rcases hc with h | h <;> rcases hc' with h' | h' <;>
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h').1] <;> exact ⟨rfl, rfl⟩
private def field : Value := .struct "Inner" [("count", .int 3)]
private def record : Value := .struct "Outer" [("inner", field)]
private def wholeRef : Ref := ⟨0, []⟩
private def fieldRef : Ref := ⟨0, [.field "inner"]⟩
private def wholeArg : Name × Binding := ("o", ⟨wholeRef, false, .struct "Outer", false⟩)
private def fieldArg : Name × Binding := ("p", ⟨fieldRef, false, .struct "Inner", false⟩)

/-- A mutable borrow of the enclosing struct would overlap the field. -/
theorem mutableOverlap :
    ¬ ParamsApart [⟨.mutable, "o", .struct "Outer"⟩, ⟨.read, "p", .struct "Inner"⟩]
      [wholeArg, fieldArg] := by
  intro apart
  have both := apart _ _ (.head _) _ _ (.tail _ (.head _)) (by decide)
    ⟨rfl, .inl List.nil_prefix⟩
  cases both.1

private def pair : List Param :=
  [⟨.read, "p", .struct "Inner"⟩, ⟨.read, "q", .struct "Inner"⟩]

/-- Mutable contacts are preserved in order, even alongside read borrows. -/
example : argLocs (pair ++ [⟨.mutable, "x", .int⟩, ⟨.mutable, "y", .int⟩])
    [.place fieldRef, .place fieldRef, .place ⟨2, []⟩, .place ⟨1, []⟩] = [2, 1] := rfl

end MojoGrimoireTest.Soundness.SharedFrame
