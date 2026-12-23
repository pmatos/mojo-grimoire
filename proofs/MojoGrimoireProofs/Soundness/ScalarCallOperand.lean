import MojoGrimoireProofs.Soundness.CheckerReads
import MojoGrimoireProofs.Soundness.ScalarCheck
import MojoGrimoireProofs.Soundness.ScalarTyping
import MojoGrimoireProofs.Soundness.ScalarArgCheck
import MojoGrimoireProofs.Soundness.StructCallCheck
import MojoGrimoireProofs.Soundness.ScalarCheckOperand
import MojoGrimoireProofs.Soundness.ScalarPrintOperand

/-!
Validating a call or a construction, in a program of the fragment,
wherever it appears: as a statement, as an operand or as a value. Every
step reads the state. Forwarded struct arguments may share a location.
The variables passed `mut` must reach distinct roots, and the call
records changes only to these roots. Success finds
the function that the call runs, or the struct it constructs, which no
variable hides, and types each argument at its parameter's or field's
type, and the call at the function's result type or the construction at
its struct; a call of `len` that no function of the program declares is
the standard library's `len`, of an `Int` or of a list variable, and of
the type `Int`; a call of `print` that declares no function and no struct
and that no variable hides is the standard library's `print`, of the type
`None`. The call gives no reference, so the check is the same however the
call's value is used.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- In a frame of scalars and lists, a successful check that rejects a
called variable finds no variable of the name `f`: neither an `Int`, a
`Bool` nor a list can be called. -/
theorem rejectCalledVar_unbound (prog : Program) {s : Check.State} (f : Name) (typing : CheckM Unit)
    (locals : ∀ v ∈ s.vars, v.name = f → (v.ty = .int ∨ v.ty = .bool) ∨ ∃ u, v.ty = .list u) :
    CheckReads (rejectCalledVar prog f typing) s (fun _ => s.vars.find? (·.name == f) = none) := by
  unfold rejectCalledVar findVar
  apply CheckReads.bind (P := fun r => r = s.vars.find? (·.name == f))
  · exact CheckReads.bind (CheckReads.get s) fun _ same => CheckReads.pure _ (by rw [same])
  rintro _ rfl
  cases found : s.vars.find? (·.name == f) with
  | none => exact (CheckReads.rejectMisfit _ _ _).weaken fun _ _ => rfl
  | some v =>
    have name : v.name = f := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == f) found)
    rcases locals v (List.mem_of_find?_eq_some found) name with (ty | ty) | ⟨u, ty⟩ <;>
      simp only [Option.map_some, ty, lacks, hasMethod] <;> exact CheckReads.rejectAfter _ _

/-- Resolving the callee of a call reads the state. -/
theorem resolveCalleeReads (prog : Program) (f : Name) (recv : CheckM Unit) (s : Check.State) :
    CheckReads (resolveCallee prog f recv) s (fun _ => True) := by
  unfold resolveCallee
  apply CheckReads.bind (findVarReads f s)
  intro _ _
  split
  · apply CheckReads.bindGet
    intro _
    split
    · exact CheckReads.afterAny fun _ _ => CheckReads.fail _
    · exact CheckReads.pure _ trivial
  · exact CheckReads.pure _ trivial

end MojoGrimoire.Soundness
