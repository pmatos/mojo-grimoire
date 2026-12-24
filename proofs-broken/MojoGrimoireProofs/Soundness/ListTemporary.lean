import MojoGrimoireProofs.Check.ListPassing
import MojoGrimoireProofs.Soundness.ListDeclCheck
import MojoGrimoireProofs.Soundness.StructArgs
import MojoGrimoireProofs.Soundness.ListLiteral
import MojoGrimoireProofs.Soundness.StructArgument

/-!
The read-only list literal case for the mixed argument induction of
#36 step 4. Checking uses the scalar argument induction hypothesis for
each element. Preparation evaluates the operands now, leaving a pending
literal. Loading reads it in the later store, allocating a fresh cell.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Checking a read-only list argument types its elements at the
parameter's element type and records no place for the temporary.
The premise on each element is independent of the enclosing signature. -/
theorem checkListTemporary {prog : Program} {s : Check.State} {u : Ty} {es : List Expr} {L R : List Name}
    {P : List (Name × Ty)} (fragment : OpFunctions prog) (locals : LocalVars L R P s.vars)
    (elem : u = .int ∨ u = .bool) (exprs : ∀ e ∈ es, opExpr prog P e = true)
    (each : ∀ e ∈ es, ∀ k ref, CheckReads (checkExprAs prog ref e) (booked s k)
      (ScalarTypedAs prog (Strict s) s.vars e))
    {callee : Name} (ordinary : OrdinaryCallee callee) (name : Name) (t : Ty) :
    CheckReads (checkArg prog .call callee ⟨.read, name, .list t⟩ .call (.list (.list u) es)) s
      (fun l => u = t ∧ (∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) ∧ l.1 = []) := by
  refine CheckReads.agrees ?_ (checkArg_readListLiteral prog ordinary name t elem)
  have fixed : ScalarCheck.fixedTy (.list u) = true := by rcases elem with rfl | rfl <;> rfl
  have params : ∀ prm ∈ es.map (fun _ => (⟨.owned, "value", u⟩ : Param)), ArgParam prog prm := by
    intro prm mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact ArgParam.owned rfl (by rcases elem with rfl | rfl <;> exact ⟨rfl, rfl⟩)
  apply CheckReads.bind (CheckReads.bind (CheckReads.get s) (Q := fun _ => True) fun _ _ => CheckReads.pure _ trivial)
  intro stands _
  refine CheckReads.bind (P := fun _ => ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u)
    (ScalarCheck.standingReads ?_) ?_
  · refine CheckReads.bind (ScalarCheck.scalarArguments (s := booked s ⟨s.slotted, s.slotFrom, stands⟩)
      fragment locals .call (callee := typeName (.list u)) list_ordinary .operand nofun es.length es.length _ es
      params (fun e mem => opArg_of_expr (exprs e mem)) (NoMutableElement.owned (by
        intro prm mem
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        rfl)) fun a mem k ref => each a mem k ref) ?_
    rintro ls ⟨-, typed⟩
    unfold buildArg
    apply CheckReads.bind (recheckBuiltReads prog es ls _)
    intro _ _
    have all : ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u := by
      intro e mem
      obtain ⟨prm, hp⟩ := exists_zip_of_mem_left
        (ys := es.map fun _ => (⟨.owned, "value", u⟩ : Param)) (by simp) mem
      have here := (typed e prm hp).1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip hp).2
      exact here
    apply CheckReads.bind (CheckReads.get _)
    intro st _
    split
    · exact (CheckReads.bind (Q := fun _ => True) (loadStandingReads prog exprs false (.list u) _) fun _ _ => CheckReads.pure _ trivial).weaken
        fun _ _ => all
    · exact CheckReads.pure _ all
  · intro _ typed
    apply CheckReads.bind (ScalarCheck.expectSame .call (.list t) (.list u) fixed)
    intro _ same
    apply CheckReads.bind (ScalarCheck.markReads s)
    intro _ _
    exact CheckReads.pure _ ⟨Ty.list.inj same, typed, rfl⟩

end MojoGrimoire.Soundness
