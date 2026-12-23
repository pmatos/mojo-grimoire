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

/-- Writing `x` while `r` is in scope keeps the frame. -/
theorem writeShared {prog : Program} (noDeinit : NoDeinit prog) (structs : PlainStructs prog) :
    ScalarFrame prog (#[.int 1, .int 2].set! 0 (.int 5)) (setVar.go x [r, x, a, b]) env :=
  (shared noDeinit).writeVar (by simp) rfl rfl rfl (by simp [x]) rfl (intCell x 5 (.inl rfl) rfl rfl)

private def inner : StructDecl :=
  ⟨"Inner", [("count", .int)], .none, true, none, none, [], [], false, []⟩

private def outer : StructDecl :=
  ⟨"Outer", [("inner", .struct "Inner")], .none, true, none, none, [], [], false, []⟩

private def nested : Program := { structs := [inner, outer], funs := [] }

/-- The bindings for two read-only arguments, `o` and `o.inner`, can
share one cell at different paths. -/
theorem nestedParamsShare :
    ParamCells nested [⟨.read, "o", .struct "Outer"⟩, ⟨.read, "p", .struct "Inner"⟩]
      #[record] [wholeArg, fieldArg] := by
  have inside : WholeValue nested (.struct "Inner") field :=
    .struct (sd := inner) rfl (.cons (.scalar (.int 3)) .nil)
  have outside : WholeValue nested (.struct "Outer") record :=
    .struct (sd := outer) rfl (.cons inside .nil)
  have tail : ParamCells nested [⟨.read, "p", .struct "Inner"⟩] #[record] [fieldArg] :=
    (ParamCells.nil nested #[record]).cons rfl fieldRef field rfl rfl (.inl inside)
      (.inr ⟨.inl ⟨rfl, "Inner", rfl⟩, by simp, "Outer", [("inner", field)], rfl⟩) (by simp)
  refine tail.cons rfl wholeRef record rfl rfl (.inl outside) (.inl rfl) ?_
  intro q c mem _
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
  exact ⟨rfl, rfl⟩

/-- A struct field can be passed directly, with no fresh temporary. -/
theorem forwardedField (name : Name) :
    ArgAt nested [wholeArg] #[record] ⟨.read, name, .struct "Inner"⟩ (.place fieldRef) :=
  .inr (.inl ⟨.inl ⟨rfl, "Inner", rfl⟩, ⟨wholeArg, .head _, rfl, List.nil_prefix⟩, ⟨"Outer", [("inner", field)], rfl⟩,
    field, rfl, .struct (sd := inner) rfl (.cons (.scalar (.int 3)) .nil)⟩)

/-- Passing `o.inner` twice binds both parameters to the same part of
the original cell, without allocating a temporary. -/
theorem bindRepeatedField :
    ParamCells nested pair #[record] [fieldArg, ("q", fieldArg.2)] := by
  let m : Machine := ⟨#[record], #[], 0⟩
  let args : List Arg := [.place fieldRef, .place fieldRef]
  have typed : ∀ prm arg, (prm, arg) ∈ pair.zip args → ArgAt nested [wholeArg] m.store prm arg := by
    intro prm arg mem
    simp only [pair, args, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact forwardedField _
  have bound := (bindParams_scalar 1 m (by simp [pair]) rfl typed
    (PlacesApart.ofRoots typed (by decide)) (by decide) (by simp [args, tempLocs])).run
  have result : (bindParams nested 1 pair args).run m = (.ok [fieldArg, ("q", fieldArg.2)], m) := rfl
  rw [result] at bound
  exact bound.2.1

end MojoGrimoireTest.Soundness.SharedFrame
