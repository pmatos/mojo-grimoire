import MojoGrimoireProofs.Check.ElaborationTypeFields

/-!
Release schedules in the type pass that destroy the old target of an
assignment through a local reference in place. In a quiet state outside
instantiation, the one release of the assigned reference keeps the state,
and the strict releases before and after it keep every visible declaration.
-/

namespace MojoGrimoire.Check.TypeCleanup

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallInput

/-- The name, declared type and access mode of a binding. -/
def bindingKey (v : VarState) : Name × Ty × Access := (v.name,v.ty,v.access)

/-- Two lists of bindings with the same names, declared types and access
modes, position by position. -/
def Aligned (a b : List VarState) : Prop := a.map bindingKey = b.map bindingKey

theorem Aligned.refl (a : List VarState) : Aligned a a := rfl

theorem Aligned.trans {a b c : List VarState} (h : Aligned a b) (more : Aligned b c) : Aligned a c :=
  Eq.trans h more

theorem Aligned.symm {a b : List VarState} (h : Aligned a b) : Aligned b a := Eq.symm h

theorem Aligned.find {a b : List VarState} (h : Aligned a b) (x : Name) (v : VarState)
    (seen : a.find? (·.name == x) = some v) :
    ∃ w, b.find? (·.name == x) = some w ∧ w.ty = v.ty ∧ w.access = v.access := by
  induction a generalizing b with
  | nil => cases seen
  | cons u us ih =>
    cases b with
    | nil => cases h
    | cons w ws =>
      simp only [Aligned,List.map_cons,List.cons.injEq,bindingKey,Prod.mk.injEq] at h
      obtain ⟨⟨name,ty,access⟩,tail⟩ := h
      by_cases hit : u.name = x
      · simp [hit] at seen
        subst seen
        exact ⟨w,by simp [← name,hit],ty.symm,access.symm⟩
      · simp [hit] at seen
        obtain ⟨r,found,rty,raccess⟩ := ih tail seen
        exact ⟨r,by simp [← name,hit,found],rty,raccess⟩

/-- Two states agree on everything but their variable records, whose
names, declared types and access modes agree position by position. -/
def Same (s out : State) : Prop :=
  Aligned s.vars out.vars ∧ out = {s with vars := out.vars}

theorem Same.fwd {s out : State} (h : Same s out) : Extends s out :=
  fun x v seen => h.1.find x v seen

theorem Same.bwd {s out : State} (h : Same s out) : Extends out s :=
  fun x v seen => h.1.symm.find x v seen

theorem Same.refl (s : State) : Same s s := ⟨Aligned.refl _,rfl⟩

theorem Same.trans {s mid out : State} (h : Same s mid) (more : Same mid out) : Same s out := by
  refine ⟨h.1.trans more.1,more.2.trans ?_⟩
  exact congrArg (fun st => {st with vars := out.vars}) h.2

theorem Same.phase {s out : State} (h : Same s out) (phase : s.phase ≠ .inst) : out.phase ≠ .inst := by
  rw [h.2]; exact phase

/-- One step of the loop of `endDrops`, from the flag that records whether
the assigned place has already released the old value it replaces. The
place an assignment replaces may be destroyed in the value of an operation
that builds the new value in place: the value a reference bound with `ref`
points to, or an element (#251, #309). -/
def endStep (prog : Program) (target : Option Place) (p : Place) (replaced : Bool) :
    CheckM (ForInStep Bool) := do
  let v ← lookup (splitPlace p).1
  if v.access matches .alias .. then
    unless target == some p && !replaced do throw (CheckError.transferFromElement p)
    unless v.access.canChange do throw (CheckError.immutablePlace p)
    discard (readPlace prog p)
    checkDeath prog v (splitPlace p).2
    for q in resolvePlace (← get).vars p do
      let (x, path) := splitPlace q
      checkPartEnd prog (← lookup x) path
    dropCall prog p
    pure (.yield true)
  else
    checkDrop prog p false target
    pure (.yield replaced)

theorem endDrops_loop (prog : Program) (ps : List Place) (t : Ty) (target : Option Place) :
    endDrops prog ps t target = (do let _ ← forIn ps false (endStep prog target); pure t) := rfl

/-- A mutable local reference whose place is typed and whose origins are
visible. -/
def Replaceable (p : Program) (s : State) (q : Place) : Prop :=
  ∃ v t os ss tmp, visible (splitPlace q).1 s = some v ∧ v.access = .alias os ss true tmp ∧
    (placeTy p q).run s = .ok (t,s) ∧ ∀ o ∈ os, ∃ w, visible (splitPlace o).1 s = some w

/-- The releases of an expression boundary: strict releases of legal
places, with at most one release of the assigned local reference, the
in-place target, among them. -/
def Schedule (p : Program) (s : State) (target : Option Place) (ds : List Place) : Prop :=
  (∀ d ∈ ds, Legal p s d) ∨ ∃ before q after, ds = before ++ q :: after ∧ target = some q ∧
    (∀ d ∈ before, Legal p s d) ∧ Replaceable p s q ∧ ∀ d ∈ after, Legal p s d

/-- Two states agree on everything but their variable records and the
changes of the current statement, and their bindings agree in shape. -/
def Kept (s out : State) : Prop :=
  Aligned s.vars out.vars ∧ out = {s with vars := out.vars, changes := out.changes}

end MojoGrimoire.Check.TypeCleanup
