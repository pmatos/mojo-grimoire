import MojoGrimoireProofs.Soundness.ListMethodStmt

/-! A whole-local assignment fills the destination using either
a complete list literal or a scalar result from `pop`. The destination is owned or a `mut` parameter. The frame allows
the initializer's confined effects before the destination is written. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A whole-local assignment preserves the checked frame if its value
evaluates in the whole frame with confined effects. The new value may
be a complete scalar or a complete list. -/
theorem RunsStmt.assignRootValue {prog : Program} {res : Ty} {vars : List VarState} {e : Expr}
    {old new : VarState} (member : old ∈ vars) (localType : LocalTy old.ty)
    (name : new.name = old.name) (type : new.ty = old.ty) (access : new.access = old.access)
    (writable : old.access = .owned ∨ old.access = .mutable) (held : initialized new.held [] = false) (plain : PlainValue e)
    (other : assignsSelf (.var old.name) e = false)
    (value : ∀ fuel env m, SafeCalls prog fuel → ScalarFrame prog m.store vars env →
      Executes (evalExpr prog fuel env e true) m
        (fun w store => LocalValue old.ty w ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store)) :
    RunsStmt prog res vars (setVar.go new vars) true (.assign (.var old.name) e) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  have noStruct : ∀ S, old.ty ≠ .struct S := by
    rcases localType with (h | h) | ⟨_, h, _⟩ <;> simp [h]
  have cell (w) (oldValue : LocalValue old.ty w) : ScalarCell new w := by
    have typed : LocalValue new.ty w := type.symm ▸ oldValue
    have allowed : ScalarAccess old.access := by rcases writable with h | h <;> simp [ScalarAccess, h]
    exact .filled (access.symm ▸ allowed) typed held
  apply (execLocalAssign frame member name type access writable plain (by simp [other]) noStruct cell false
    (fun n lt => value n env m (calls.mono (Nat.le_of_lt lt)) frame)).weaken
  rintro _ _ ⟨rfl, after, localEffect⟩
  exact ScopePost.same after (setVar_names new vars) localEffect


/-- An accepted assignment of a pop result changes the list and the
destination local, and preserves the frame. -/
theorem checkedListMutationAssign {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L R : List Name} {P : List (Name × Ty)} {x recv name : Name} {res : Ty} {args : List Expr}
    (locals : ScalarVars L R P s.vars) (out : x ∉ L) (notR : x ∉ R) (notP : P.lookup x = none)
    (alone : CheckReads (checkExprAs prog true (.method (.var recv) name args)) s
      (ListMutation prog (Strict s) s.vars (.method (.var recv) name args)))
    (checked : CheckReads (checkExprAs prog false (.method (.var recv) name args)) (booked s ⟨s.slotted, s.slotFrom, false, s.owed⟩)
      (ListMutation prog (Strict s) s.vars (.method (.var recv) name args)))
    (ok : (checkSimple prog fd (.assign (.var x) (.method (.var recv) name args))).run s = .ok ((), s')) :
    CheckedScalarStmt prog L R P res (.assign (.var x) (.method (.var recv) name args)) s s' := by
  obtain ⟨old, new, found, writable, oldName, newName, layout, typed, full, held, state⟩ :=
    ScalarAssign.assignedRootSource locals notR (Check.checkExprAs_methodRootModes prog recv name x args)
      rfl rfl (fun _ => ListMutation.fixed)
      (CheckReads.bind alone fun _ _ => CheckReads.pure _ trivial) checked ok
  have accessible := congrArg (fun q => q.2.2) layout
  have sameType := congrArg (fun q => q.2.1) layout
  have member := List.mem_of_find?_eq_some found
  have scalar := (locals.access.scalar member (oldName ▸ out) (oldName ▸ notR) (by rwa [oldName])).2
  rw [state]
  refine .ofScope locals rfl (fun strict => ?_) ?_ rfl rfl rfl
  · rw [← oldName]
    exact RunsStmt.assignRootValue member (.inl scalar) (newName.trans oldName.symm) sameType.symm accessible.symm
      writable held typed.plain.1 rfl
      (fun _ _ _ calls frame => typed.evalLocal strict scalar frame calls)
  · apply ScalarChanges.assignVar notR
    rw [← newName]
    exact ScalarChanges.assign locals.distinct (newName ▸ found) layout full held


/-- An accepted assignment of a list literal fills the local list and
retains the rest of the checker and interpreter frame. -/
theorem checkedListLiteralAssign {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L R : List Name} {P : List (Name × Ty)} {x : Name} {u res : Ty} {es : List Expr}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars) (notR : x ∉ R)
    (elem : u = .int ∨ u = .bool)
    (exprs : ∀ e ∈ es, opExpr prog P e = true) (uses : ∀ e ∈ es, opListUses prog L R e = true)
    (ok : (checkSimple prog fd (.assign (.var x) (.list (.list u) es))).run s = .ok ((), s')) :
    CheckedScalarStmt prog L R P res (.assign (.var x) (.list (.list u) es)) s s' := by
  have valueMode : checkExprAs prog false (.list (.list u) es) false (some (.var x)) =
      checkExpr prog (.list (.list u) es) := by
    unfold checkExpr
    rw [checkExprAs, checkExprAs] <;> first | (intros; contradiction) | rfl
  obtain ⟨old, new, found, writable, oldName, newName, layout, ⟨type, elements⟩, full, held, state⟩ :=
    ScalarAssign.assignedRootSource locals notR valueMode rfl rfl (fun t typed => by rw [typed.1]; rfl)
      (CheckReads.bind (checkedListLiteral mode fragment locals.noTemps locals.access elem exprs uses true) fun _ _ =>
        CheckReads.pure _ trivial)
      (checkedListLiteral (s := booked s _) ⟨mode.phase, mode.quiet⟩ fragment locals.noTemps locals.access elem exprs
        uses) ok
  have accessible := congrArg (fun q => q.2.2) layout
  have sameType := congrArg (fun q => q.2.1) layout
  rw [state]
  refine .ofScope locals rfl (fun strict => ?_) ?_ rfl rfl rfl
  · rw [← oldName]
    apply RunsStmt.assignRootValue (List.mem_of_find?_eq_some found) (.inr ⟨u, type, elem⟩)
      (newName.trans oldName.symm) sameType.symm accessible.symm writable held
      ⟨fun _ _ _ _ eq => (by cases eq), rfl⟩ rfl
    intro fuel env m calls frame
    exact (evalListLiteral frame elem (fun e mem => (elements e mem).strict strict) calls true).weaken
      fun _ _ ⟨valued, grown⟩ => ⟨type.symm ▸ valued, frame.overwrite grown, Confined.ofOverwrites grown⟩
  · apply ScalarChanges.assignVar notR
    rw [← newName]
    exact ScalarChanges.assign locals.distinct (newName ▸ found) layout full held

end MojoGrimoire.Soundness
