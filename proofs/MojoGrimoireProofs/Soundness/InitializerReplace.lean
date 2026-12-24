import MojoGrimoireProofs.Soundness.InitializerRun

/-!
A value return in an initializer runs a replacement followed by a bare
return. The expression can allocate and mutate scalar parameters. When
it reads the receiver, its temporary is allocated after those effects
and moved out before cleanup. Otherwise evaluation starts with the
receiver already cleared.

The block rule in `InitializerReturn` supplies the old receiver’s
lifetime guarantee from validation, separately from the expression
guarantee at smaller fuel.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {name : Name} {rest env : Env} {loc fuel : Nat}
  {val : Value} {m : Machine} {refs : Bool} {e : Expr} {old : Array Value}

/-- A conditional drop leaves an empty receiver alone. -/
def clearedReceiver (v : Value) : Value := if v.empty then v else v.blank

/-- Moving from the fresh cell leaves it empty, including for a struct
with no fields. -/
theorem takeInitializerTemp {i : Nat}
    (temp : env.lookup "%init" = some ⟨⟨i, []⟩, true, .unknown, false, none⟩)
    (slot : m.store[i]? = some val) (whole : WholeValue prog (.struct name) val) :
    Executes (evalExpr prog fuel env (.transfer (.var "%init"))) m
      (fun w store => w = val ∧ store = m.store.setIfInBounds i val.blank) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    apply Executes.nested 1
    apply (readVariableRef temp prog n m).bindExec
    unfold take
    apply (readReceiver slot whole).bindExec
    apply (writeRoot slot val.blank).bind
    exact fun _ _ stored => Executes.pure ⟨rfl, stored⟩

/-- Empty structs may already be whole at entry. Clearing such a
receiver still leaves an admissible value in its cell. -/
theorem initialReceiver {sd : StructDecl} {blank : Value}
    (found : Check.Declares prog sd.name sd)
    (ready : ReceiverPathReady prog (.struct sd.name) [[]] blank)
    (empty : blank.empty = !sd.fields.isEmpty) :
    blank.empty = true ∨
      (WholeValue prog (.struct sd.name) blank ∧
        InitializerValue prog (.struct sd.name) blank.blank) := by
  by_cases zero : sd.fields = []
  · cases ready.typed with
    | uninit leaf => exact absurd rfl (leaf sd.name)
    | emptyStruct => exact .inl rfl
    | scalar scalar => cases scalar
    | struct selected fields =>
      cases selected.symm.trans found
      rw [zero] at fields
      cases fields
      exact .inr ⟨.struct found (by rw [zero]; exact .nil), .emptyStruct found zero⟩
  · exact .inl (by rw [empty, List.isEmpty_eq_false_iff.mpr zero]; rfl)

end MojoGrimoire.Soundness
