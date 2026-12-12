import MojoGrimoire.Soundness.InitializerErase
import MojoGrimoire.Soundness.ScalarCheckExpr

/-!
Scalar operations on the ordinary parameters of an initializer. The
constructing receiver has no alias. It can therefore stay in the frame
for validation of mutable argument locations and exclusivity, even
though the scalar operand cannot read it.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

variable {prog : Program} {name : Name} {ps : List Param} {s : Check.State}
  {v : VarState} {e : Expr}

theorem ReceiverFrame.callVars (frame : ReceiverFrame name ps s v) : CallVars [] s.vars := by
  refine ⟨?_, frame.origins, fun ne => absurd rfl ne⟩
  intro w mem
  rw [frame.vars, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
    exact .inl (Check.paramState_notAlias p)
  · exact .inl (by rw [frame.out]; simp)

/-- A name other than the receiver's denotes an ordinary parameter. -/
theorem ReceiverFrame.scalar (frame : ReceiverFrame name ps s v)
    (ordinary : ∀ p ∈ ps, scalarParam p = true ∧ isTempName p.name = false)
    {w : VarState} (mem : w ∈ s.vars) (other : w.name ≠ "self") :
    ScalarAccess w.access ∧ (w.ty = .int ∨ w.ty = .bool) := by
  rw [frame.vars, List.mem_append, List.mem_singleton] at mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (mem.resolve_right (fun eq => other (eq ▸ frame.named)))
  have scalar := (ordinary p (List.mem_reverse.mp hp)).1
  exact ⟨(paramState_scalar scalar).2.2.1, by rw [Check.paramState_ty]; exact (scalarParam_parts scalar).2⟩

theorem ReceiverFree.free (h : ReceiverFree prog e) : callsFree prog e = true := by
  induction h with
  | int | bool | var => rfl
  | unary _ ih => exact ih
  | binary _ _ l r => simp [callsFree, l, r]
  | call _ callee _ _ ih => simpa [callsFree, callee.free, callsFreeArgs_eq_all, List.all_eq_true] using ih

theorem ReceiverFree.operand (h : ReceiverFree prog e) : opExpr prog [] e = true :=
  opExpr_of_scalar e h.scalar h.free

/-- A successful check derives the ordinary scalar typing, including
the result and argument types, exclusivity and mutability of every call.
It leaves the receiver and ordinary parameters in place. -/
theorem ReceiverFree.checked (h : ReceiverFree prog e) (fragment : OpFunctions prog)
    (frame : ReceiverFrame name ps s v)
    (ordinary : ∀ p ∈ ps, scalarParam p = true ∧ isTempName p.name = false) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef e) s (ScalarTypedAs prog (Strict s) s.vars e) := by
  have mode : ScalarMode s := ⟨.inl frame.strict.2, frame.quiet⟩
  induction h generalizing asRef with
  | int i => rw [Check.checkExprAs_int]; exact CheckReads.pure _ (.int i)
  | bool b => rw [Check.checkExprAs_bool]; exact CheckReads.pure _ (.bool b)
  | @var x other =>
    intro c t next ok
    cases found : s.vars.find? (·.name == x) with
    | none => rw [unknownVariable (s := {s with changes := c}) found] at ok; contradiction
    | some w =>
      have named : w.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      obtain ⟨access, scalar⟩ := frame.scalar ordinary (List.mem_of_find?_eq_some found) (by rwa [named])
      obtain ⟨rfl, rfl, init⟩ :=
        checkedVariableAs (s := {s with changes := c}) (mode.changes c) found access scalar ok
      exact ⟨rfl, .var found access scalar init⟩
  | unary arg ih => exact scalarUnaryReads asRef arg.operand (ih _)
  | binary left right ihl ihr =>
    have noTemps : s.vars.any (isTempName ·.name) = false := by
      rw [List.any_eq_false]
      intro w mem
      rw [frame.vars, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
        rw [Check.paramState_name]
        simp [(ordinary p (List.mem_reverse.mp hp)).2]
      · rw [frame.named, isTempName, String.startsWith_string_iff]
        decide
    exact scalarBinaryReads asRef fragment noTemps frame.callVars left.operand right.operand ihl ihr
  | @call f fd args other callee params each ih =>
    have names : ∀ w ∈ s.vars, w.name = f → (w.ty = .int ∨ w.ty = .bool) ∨ ∃ u, w.ty = .list u :=
      fun w mem eq => .inl (frame.scalar ordinary mem (by rwa [eq])).2
    have sig : callSig prog f = .ok (funSig fd false) := by
      cases found : callSig prog f with
      | error err => exact absurd ((callSig_error callee.free found).symm.trans callee.found) (by simp)
      | ok sig =>
        obtain ⟨fd', selected, rfl⟩ := callSig_ok callee.free found
        cases Option.some.inj (selected.symm.trans callee.found)
        rfl
    have h := ReceiverFree.call other callee params each
    have fields := (opArg_call (opArg_of_expr h.operand)).2.1
    rw [Check.checkExprAs_call]
    dsimp only
    split
    all_goals
      apply CheckReads.bind (resolveCalleeReads prog f _ s)
      intro _ _
      try (apply CheckReads.bind (typeFirstReads _ _ _ _ s); intro _ _)
      apply CheckReads.bind (requireInPlaceReads _ _ s)
      intro _ _
      apply CheckReads.bind (rejectCalledVar_unbound prog f _ names)
      intro _ unbound
      rw [sig]
      exact checkedNamedCall mode fragment frame.callVars callee unbound fields
        (opNoElemMut_scalar (scalarCall_args h.scalar)) (fun a mem _ => ih a mem) _ _ _ _

end MojoGrimoire.Soundness
