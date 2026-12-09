import MojoGrimoire.Soundness.ListMethodStmt

/-! A whole-local assignment fills the destination using either
a complete list literal or a scalar result from `pop`. The frame allows
the initializer's confined effects before the destination is written. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A whole-local assignment preserves the checked frame if its value
evaluates in the whole frame with confined effects. The new value may
be a complete scalar or a complete list. -/
theorem RunsStmt.assignRootValue {prog : Program} {res : Ty} {vars : List VarState} {e : Expr}
    {old new : VarState} (member : old ∈ vars) (localType : LocalTy old.ty)
    (name : new.name = old.name) (type : new.ty = old.ty) (access : new.access = old.access)
    (held : initialized new.held [] = false)
    (value : ∀ fuel env m, SafeCalls prog fuel → ScalarFrame prog m.store vars env →
      Executes (evalExpr prog fuel env e) m
        (fun w store => LocalValue old.ty w ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store)) :
    RunsStmt prog res vars (setVar.go new vars) true (.assign (.var old.name) e) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  have noStruct : ∀ S, old.ty ≠ .struct S := by
    rcases localType with (h | h) | ⟨_, h, _⟩ <;> simp [h]
  obtain ⟨_, _, _, _, oldCell⟩ := frame.lookupLocal member noStruct
  have cell (w) (oldValue : LocalValue old.ty w) : ScalarCell new w := by
    have typed : LocalValue new.ty w := type.symm ▸ oldValue
    refine ⟨access.symm ▸ oldCell.access, typed.ty, .inr typed, fun _ => typed, by simp [held], ?_⟩
    intro borrowed
    have previous := oldCell.borrowed (access ▸ borrowed)
    have scalar : old.ty = .int ∨ old.ty = .bool := by
      generalize old.ty = t at previous ⊢
      cases previous <;> simp
    exact typed.toScalar (type.symm ▸ scalar)
  apply (execLocalAssign frame member name type access noStruct cell false
    (fun n lt => value n env m (calls.mono (Nat.le_of_lt lt)) frame)).weaken
  rintro _ _ ⟨rfl, after, localEffect⟩
  exact ScopePost.same after (setVar_names new vars) localEffect


/-- A checked list mutation has no construction conflict when its
result is assigned to a whole scalar local. -/
theorem ListMutation.constructedRoot {prog : Program} {s : Check.State} {e : Expr} {t : Ty}
    {x : Name} {old : VarState}
    (typed : ListMutation prog (Strict s) s.vars e t)
    (target : s.vars.find? (·.name == x) = some old) (access : ∀ a ∈ s.vars, ScalarAccess a.access) :
    CheckReads (checkConstructed prog (.var x) e) s (fun _ => True) := by
  intro c result next ok
  have finish {recv name : Name} {args : List Expr} {u : Ty} {sig : Signature}
      (receiver : ListReceiver (Strict s) s.vars recv u)
      (known : methodSig prog (.list u) name args.length = .ok sig)
      (changed : changedArgs prog sig.allParams (.place (.var recv) :: args) = pure [.var recv])
      (borrowed : borrowingArgs prog sig.allParams (.place (.var recv) :: args) = [.place (.var recv)])
      (passes : (checkConstructed prog (.var x) (.method (.var recv) name args)).run {s with changes := c} =
        .ok (result, next)) : next = {s with changes := next.changes} ∧ True := by
    obtain ⟨_, found, list, _, _⟩ := receiver
    have oldAccess := (access _ (List.mem_of_find?_eq_some target)).notAlias
    have recvAccess := (access _ (List.mem_of_find?_eq_some found)).notAlias
    rw [Check.checkConstructed_listMethodRoot (s := {s with changes := c}) target found list
      oldAccess recvAccess known changed borrowed] at passes
    cases passes
    exact ⟨rfl, trivial⟩
  cases typed with
  | @append recv element u receiver _ =>
    let sig : Signature := ⟨some ⟨.mutable, "self", .list u⟩, [⟨.owned, "value", u⟩], .noneType, none, false⟩
    exact finish (sig := sig) receiver rfl rfl rfl ok
  | @popLast recv u receiver =>
    let sig : Signature := ⟨some ⟨.mutable, "self", .list t⟩, [], t, none, true⟩
    exact finish (sig := sig) receiver rfl rfl rfl ok
  | @popIndex recv index u receiver _ =>
    let sig : Signature := ⟨some ⟨.mutable, "self", .list t⟩, [⟨.read, "i", .int⟩], t, none, true⟩
    exact finish (sig := sig) receiver rfl rfl rfl ok

/-- An accepted assignment of a pop result changes the list and the
destination local, and preserves the frame. -/
theorem checkedListMutationAssign {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L : List Name} {P : List (Name × Ty)} {x recv name : Name} {res : Ty} {args : List Expr}
    (locals : ScalarVars L P s.vars) (out : x ∉ L) (notP : P.lookup x = none)
    (checked : CheckReads (checkExprAs prog false (.method (.var recv) name args)) s
      (ListMutation prog (Strict s) s.vars (.method (.var recv) name args)))
    (ok : (checkSimple prog fd (.assign (.var x) (.method (.var recv) name args))).run s = .ok ((), s')) :
    CheckedScalarStmt prog L P res (.assign (.var x) (.method (.var recv) name args)) s s' := by
  obtain ⟨old, new, found, _, oldName, newName, layout, typed, full, held, state⟩ :=
    ScalarAssign.assignedRootSource locals (Check.checkExprAs_methodRootModes prog recv name x args)
      rfl rfl checked (fun _ h t => t.constructedRoot h (fun v mem => (locals.access v mem).1)) ok
  have accessible := congrArg (fun q => q.2.2) layout
  have sameType := congrArg (fun q => q.2.1) layout
  have member := List.mem_of_find?_eq_some found
  have scalar := (locals.access.scalar member (oldName ▸ out) (by rwa [oldName])).2
  rw [state]
  refine .ofScope locals rfl (fun strict => ?_) ?_ rfl rfl rfl
  · rw [← oldName]
    exact RunsStmt.assignRootValue member (.inl scalar) (newName.trans oldName.symm) sameType.symm accessible.symm held
      (fun _ _ _ calls frame => typed.evalLocal strict scalar frame calls)
  · rw [← newName]
    exact ScalarChanges.assign locals.distinct (newName ▸ found) layout full held


/-- An accepted assignment of a list literal fills the local list and
retains the rest of the checker and interpreter frame. -/
theorem checkedListLiteralAssign {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L : List Name} {P : List (Name × Ty)} {x : Name} {u res : Ty} {es : List Expr}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L P s.vars)
    (elem : u = .int ∨ u = .bool)
    (exprs : ∀ e ∈ es, opExpr prog P e = true) (uses : ∀ e ∈ es, opListUses prog L e = true)
    (ok : (checkSimple prog fd (.assign (.var x) (.list (.list u) es))).run s = .ok ((), s')) :
    CheckedScalarStmt prog L P res (.assign (.var x) (.list (.list u) es)) s s' := by
  have checked := checkedListLiteral mode fragment locals.noTemps locals.access elem exprs uses
  have valueMode : checkExprAs prog false (.list (.list u) es) false (some (.var x)) =
      checkExpr prog (.list (.list u) es) := by
    unfold checkExpr
    rw [checkExprAs, checkExprAs] <;> first | (intros; contradiction) | rfl
  obtain ⟨old, new, found, _, oldName, newName, layout, ⟨type, elements⟩, full, held, state⟩ :=
    ScalarAssign.assignedRootSource locals valueMode rfl rfl checked (by
      intro _ _ _
      rw [Check.checkConstructed_value prog (.var x) (e := .list (.list u) es) (by intro _ _ eq; cases eq)
        (by intro _ _ _ eq; cases eq) (by intro _ _ eq; cases eq)]
      exact CheckReads.pure _ trivial) ok
  have accessible := congrArg (fun q => q.2.2) layout
  have sameType := congrArg (fun q => q.2.1) layout
  rw [state]
  refine .ofScope locals rfl (fun strict => ?_) ?_ rfl rfl rfl
  · rw [← oldName]
    apply RunsStmt.assignRootValue (List.mem_of_find?_eq_some found) (.inr ⟨u, type, elem⟩)
      (newName.trans oldName.symm) sameType.symm accessible.symm held
    intro fuel env m calls frame
    exact (evalListLiteral frame elem (fun e mem => (elements e mem).strict strict) calls).weaken
      fun _ _ ⟨valued, grown⟩ => ⟨type.symm ▸ valued, frame.overwrite grown, Confined.ofOverwrites grown⟩
  · rw [← newName]
    exact ScalarChanges.assign locals.distinct (newName ▸ found) layout full held

end MojoGrimoire.Soundness
