import MojoGrimoireProofs.Soundness.Ended.Writers

/-!
The values that `print` writes to its line when no argument is a mark of a layout or of an output.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check

/-- No mark of a layout or of an output comes first in `args`. -/
def Unmarked (args : List Expr) : Prop := ∀ f rest, args ≠ .funRef f :: rest

theorem splitLayout_plain {args : List Expr} (plain : Unmarked args) : splitLayout args = (none, args) := by
  unfold splitLayout
  split
  · exact absurd rfl (plain _ _)
  · rfl

/-- The values of a line: those of the arguments with a space between them, and the end of the line. -/
def lineValues (vs : List Written) : List Value := (vs.map Written.value).intersperse (.string " ") ++ [.string "\n"]

theorem order_plain {α : Type} (sep stop : α) (vs : List α) :
    ({} : TextLayout).order sep stop vs = [sep].intercalate (vs.map ([·])) ++ [stop] := by
  unfold TextLayout.order
  simp only [Option.bind_none, Option.getD_none]
  refine congrArg (fun values => [sep].intercalate values ++ [stop]) ?_
  generalize 0 = k
  induction vs generalizing k with
  | nil => rfl
  | cons p ps ih =>
    rw [List.zipIdx_cons, List.foldr_cons, ih (k + 1)]
    cases ps <;> rfl

theorem plainLayout_order (vs : List Written) :
    (({} : TextLayout).order (.inl " ") (.inl "\n") vs).map Written.value = lineValues vs := by
  rw [order_plain, List.map_append]
  refine congrArg (· ++ [Value.string "\n"]) ?_
  induction vs with
  | nil => rfl
  | cons v vs ih => cases vs with
    | nil => rfl
    | cons w vs =>
      rw [List.map_cons, List.map_cons, List.intercalate_cons_cons, ← List.map_cons (f := fun x : Written => [x]), List.map_append, ih]
      rfl

/-- A `print` with no mark writes its values to the output of the program. -/
theorem printLine_plain {env : Env} {operand : Expr → EvalM Operand} {load : Operand → EvalM Value} {args : List Expr} {call : GetterCall}
    (plain : Unmarked args) : printLine env operand load args call = (do
      turn
      let vs ← writtenArgs env operand load args call
      writeLine call 1 (lineValues vs)
      pure vs) := by
  have output : splitOutput args = (args, none) := by
    unfold splitOutput; split
    · exact absurd rfl (plain _ _)
    · rfl
  have direct : writesDirectly args = false := by
    unfold writesDirectly; split
    · exact absurd rfl (plain _ _)
    · rfl
  unfold printLine writtenLine
  rw [output, direct]
  simp only [outputNumber, pure_bind, Bool.false_eq_true, ite_false, splitLayout_plain plain, Option.getD_none, plainLayout_order]

theorem lineValues_show (vs : List Written) :
    String.join ((lineValues vs).map Value.show) = " ".intercalate (vs.map fun v => v.value.show) ++ "\n" := by
  unfold lineValues
  have : String.join (((vs.map Written.value).intersperse (.string " ")).map Value.show) = " ".intercalate (vs.map fun v => v.value.show) := by
    induction vs with
    | nil => rfl
    | cons v vs ih => cases vs with
      | nil => simp [String.join]
      | cons w vs =>
        have next : " ".intercalate ((v :: w :: vs).map fun v => v.value.show) =
            v.value.show ++ " " ++ " ".intercalate ((w :: vs).map fun v => v.value.show) := String.intercalate_cons_cons
        rw [next, ← ih, ← String.toList_inj]
        simp [String.toList_join, Value.show]
  rw [List.map_append, ← this, ← String.toList_inj]
  simp [String.toList_join, Value.show]

theorem lineValues_writes {vs : List Written} (all : ∀ v ∈ vs, Writes v.value) : ∀ v ∈ lineValues vs, Writes v := by
  intro v mem
  rcases List.mem_append.mp mem with mem | mem
  · have : v = .string " " ∨ v ∈ vs.map Written.value := by
      clear all
      induction vs with
      | nil => cases mem
      | cons w vs ih => cases vs with
        | nil => exact .inr mem
        | cons u vs =>
          rcases List.mem_cons.mp mem with rfl | mem
          · exact .inr (.head _)
          · rcases List.mem_cons.mp mem with rfl | mem
            · exact .inl rfl
            · exact (ih (List.mem_append_left _ mem) mem).imp id (.tail _)
    rcases this with rfl | mem
    · exact .inl ⟨_, rfl⟩
    · obtain ⟨w, among, rfl⟩ := List.mem_map.mp mem
      exact all w among
  · cases List.mem_singleton.mp mem
    exact .inl ⟨_, rfl⟩

end MojoGrimoire.Soundness.Ended
