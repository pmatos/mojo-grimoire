import MojoGrimoire.Check.ElaborationTypeOperations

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

theorem Same.silent {s out : State} (h : Same s out) (quiet : Silent s) : Silent out := by
  rw [h.2]; exact quiet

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

/-- A strict or conditional release of a legal place keeps the shape of
every binding. -/
theorem same_drop (p : Program) (q : Place) (conditional : Bool) (s : State)
    (quiet : Silent s) (phase : s.phase ≠ .inst) (legal : Legal p s q) :
    ∃ out, Same s out ∧ (checkDrop p q conditional).run s = .ok ((),out) := by
  obtain ⟨v,t,seen,typed,direct,plain,write⟩ := legal
  obtain ⟨positive,before,after,shape,past⟩ := List.find?_eq_some_iff_append.mp seen
  have nameEq : v.name = (splitPlace q).1 := by simpa using positive
  have parts : splitPlace q = (v.name,(splitPlace q).2) := by rw [nameEq]
  have skip : ∀ a ∈ before, a.name ≠ v.name := by simpa [nameEq] using past
  have start : {s with vars := before ++ v :: after} = s := by rw [← shape]
  have ran := allowed_drop p s v q _ before after parts skip phase quiet t (by rwa [start]) direct plain write conditional
  rw [start] at ran
  refine ⟨{s with vars := before ++ movedPart p v (splitPlace q).2 :: after},⟨?_,rfl⟩,ran⟩
  rw [shape]
  simp [Aligned,bindingKey,movedPart]

/-- A strict release of a legal place at any flag, in place. -/
theorem legal_step (p : Program) (target : Option Place) (q : Place) (flag : Bool) (s : State)
    (quiet : Silent s) (phase : s.phase ≠ .inst) (legal : Legal p s q) :
    ∃ out, Same s out ∧ (endStep p target q flag).run s = .ok (.yield flag,out) := by
  obtain ⟨out,frame,ran⟩ := same_drop p q false s quiet phase legal
  obtain ⟨v,_,seen,_,direct,plain,_⟩ := legal
  refine ⟨out,frame,?_⟩
  have found : (lookup (splitPlace q).1).run s = pure (v,s) := lookup_visible _ s v seen
  have released : (checkDrop p q false target).run s = pure ((),out) := by
    rw [checkDrop_target_irrelevant p q false target direct]; exact ran
  cases h : v.access <;> first | (rw [h] at plain; contradiction) | skip
  all_goals simp [endStep,StateT.run_bind,found,h,released]; rfl

theorem rebase_root (o : Place) : (q : Place) → (splitPlace (rebase o q)).1 = (splitPlace o).1
  | .var _ => rfl
  | .field a f => by
    have ih := rebase_root o a
    rcases h : splitPlace (rebase o a) with ⟨x,path⟩
    rw [h] at ih
    simp only [rebase,splitPlace,h]
    split <;> exact ih
  | .index a _ => by simpa [rebase,splitPlace] using rebase_root o a
  | .transferred a => by simpa [rebase,splitPlace] using rebase_root o a

/-- A read of a typed place in a quiet state, whose reference origins, if
any, are visible, succeeds and keeps the state. -/
theorem quiet_read (p : Program) (s : State) (q : Place) (t : Ty) (v : VarState) (quiet : Silent s)
    (typed : (placeTy p q).run s = .ok (t,s)) (seen : visible (splitPlace q).1 s = some v)
    (origins : ∀ os m sub tmp, v.access = .alias os m sub tmp → ∀ o ∈ os, ∃ w, visible (splitPlace o).1 s = some w) :
    (readPlace p q).run s = .ok (t,s) := by
  unfold readPlace
  rw [bind_value typed,bind_value (lookup_visible _ s v seen)]
  cases kind : v.access with
  | alias os mutable sub tmp =>
    have ready := quiet_origins (os.map (rebase · q)) s quiet fun o mem => by
      obtain ⟨o', mem', rfl⟩ := List.mem_map.mp mem
      rw [rebase_root]
      exact origins os mutable sub tmp kind o' mem'
    have getState : (get : CheckM State).run s = .ok (s,s) := rfl
    rw [bind_value getState]
    by_cases bad : (s.stale.contains v.name || s.interior.contains v.name) = true
    · simp only [bad,ite_true]
      have clear : (flowThrow (.invalidatedReference q)).run s = .ok ((),s) := skip_flow s quiet .uses _
      rw [bind_value clear]
      change (do let _ ← forIn (os.map (rebase · q)) PUnit.unit originsStep; pure t : CheckM Ty).run s = _
      rw [bind_value ready]; rfl
    · simp only [ite_eq_right bad]
      change (do let _ ← forIn (os.map (rebase · q)) PUnit.unit originsStep; pure t : CheckM Ty).run s = _
      rw [bind_value ready]; rfl
  | _ =>
    change (do requireInit v q; pure t : CheckM Ty).run s = _
    rw [StateT.run_bind,quiet_init v q s quiet]
    rfl


/-- In a quiet state, the end checks of the places that a reference may
point into find each root and record nothing. -/
theorem quiet_ends (p : Program) (s : State) (quiet : Silent s) (rs : List Place)
    (roots : ∀ r ∈ rs, ∃ w, visible (splitPlace r).1 s = some w) :
    (forIn rs PUnit.unit fun r (_ : PUnit) => do
      checkPartEnd p (← lookup (splitPlace r).1) (splitPlace r).2; pure (ForInStep.yield PUnit.unit) : CheckM PUnit).run s =
      .ok (.unit,s) := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨w,seen⟩ := roots r List.mem_cons_self
    rw [List.forIn_cons,StateT.run_bind]
    rw [bind_value (lookup_visible _ s w seen),bind_value (skip_end p s quiet w _)]
    exact ih fun u h => roots u (List.mem_cons_of_mem _ h)

/-- A mutable local reference whose place is typed and whose origins are
visible. -/
def Replaceable (p : Program) (s : State) (q : Place) : Prop :=
  ∃ v t os sub tmp, visible (splitPlace q).1 s = some v ∧ v.access = .alias os true sub tmp ∧
    (placeTy p q).run s = .ok (t,s) ∧ ∀ o ∈ os, ∃ w, visible (splitPlace o).1 s = some w

theorem Replaceable.extends {p : Program} {s out : State} {q : Place} (h : Replaceable p s q) (frame : Extends s out) :
    Replaceable p out q := by
  obtain ⟨v,t,os,sub,tmp,seen,kind,typed,origins⟩ := h
  obtain ⟨w,look,_,access⟩ := frame _ v seen
  refine ⟨w,t,os,sub,tmp,look,access.trans kind,preserves_place p s out s q t frame typed,?_⟩
  intro o mem
  obtain ⟨u,found⟩ := origins o mem
  obtain ⟨u',found',_,_⟩ := frame _ u found
  exact ⟨u',found'⟩

/-- The assignment's own reference releases its old target in place, once,
without changing the state. -/
theorem alias_step (p : Program) (q : Place) (s : State) (quiet : Silent s) (phase : s.phase ≠ .inst)
    (ref : Replaceable p s q) : (endStep p (some q) q false).run s = .ok (.yield true,s) := by
  obtain ⟨v,t,os,sub,tmp,seen,kind,typed,origins⟩ := ref
  have read := quiet_read p s q t v quiet typed seen (by
    intro os' m sub' tmp' h; rw [kind] at h; cases h; exact origins)
  have found : s.vars.find? (·.name == (splitPlace q).1) = some v := seen
  have resolved : resolvePlace s.vars q = os.map (rebase · q) := by
    unfold resolvePlace; rw [found]; obtain ⟨_,_,_,_,_,_,_,_⟩ := v; simp only at kind; rw [kind]
  have ends := quiet_ends p s quiet (os.map (rebase · q)) (by
    intro r mem
    obtain ⟨o,inside,rfl⟩ := List.mem_map.mp mem
    rw [rebase_root]; exact origins o inside)
  have noinst : (s.phase == .inst) = false := by cases h : s.phase <;> first | rfl | exact False.elim (phase h)
  have dropped : (dropCall p q).run s = .ok ((),s) := by simp [dropCall,noinst]; rfl
  unfold endStep
  rw [bind_value (lookup_visible _ s v seen)]
  have same : (q == q) = true := (Place.beq_iff q q).mpr rfl
  have aimed : (some q == some q && !false) = true := by
    rw [show (some q == some q) = (q == q) from rfl,same]; rfl
  have getState : (get : CheckM State).run s = .ok (s,s) := rfl
  simp only [kind,ite_true,aimed,Access.canChange]
  have disc : (discard (readPlace p q) : CheckM PUnit).run s = .ok ((),s) := by
    show (StateT.map _ (readPlace p q)).run s = _
    unfold StateT.map
    simp only [StateT.run] at read ⊢
    rw [read]; rfl
  rw [bind_value disc,bind_value getState]
  simp only [resolved]
  rw [bind_value ends,bind_value dropped]
  rfl

theorem legal_prefix (p : Program) (target : Option Place) (before rest : List Place) (flag : Bool) (s : State)
    (quiet : Silent s) (phase : s.phase ≠ .inst) (legal : ∀ q ∈ before, Legal p s q) :
    ∃ mid, Same s mid ∧ (forIn (before ++ rest) flag (endStep p target)).run s = (forIn rest flag (endStep p target)).run mid := by
  induction before generalizing s with
  | nil => exact ⟨s,Same.refl s,rfl⟩
  | cons q qs ih =>
    obtain ⟨mid,first,ran⟩ := legal_step p target q flag s quiet phase (legal q List.mem_cons_self)
    obtain ⟨out,more,tail⟩ := ih mid (first.silent quiet) (first.phase phase)
      (fun u h => (legal u (List.mem_cons_of_mem _ h)).extends first.fwd)
    refine ⟨out,first.trans more,?_⟩
    rw [List.cons_append,List.forIn_cons,StateT.run_bind,ran]
    exact tail

/-- Strict releases of legal places keep the flag. -/
theorem legal_loop (p : Program) (target : Option Place) (xs : List Place) (flag : Bool) (s : State)
    (quiet : Silent s) (phase : s.phase ≠ .inst) (legal : ∀ q ∈ xs, Legal p s q) :
    ∃ out, Same s out ∧ (forIn xs flag (endStep p target)).run s = .ok (flag,out) := by
  obtain ⟨out,frame,shift⟩ := legal_prefix p target xs [] flag s quiet phase legal
  rw [List.append_nil] at shift
  exact ⟨out,frame,shift⟩

/-- The releases of an expression boundary: strict releases of legal
places, with at most one release of the assigned local reference, the
in-place target, among them. -/
def Schedule (p : Program) (s : State) (target : Option Place) (ds : List Place) : Prop :=
  (∀ d ∈ ds, Legal p s d) ∨ ∃ before q after, ds = before ++ q :: after ∧ target = some q ∧
    (∀ d ∈ before, Legal p s d) ∧ Replaceable p s q ∧ ∀ d ∈ after, Legal p s d

/-- A schedule of releases keeps every visible declaration in a quiet state
outside instantiation, including the release of the old target of an
assignment through a local reference. -/
theorem end_target (p : Program) (s : State) (ds : List Place) (ret : Ty) (target : Option Place)
    (quiet : Silent s) (phase : s.phase ≠ .inst) (planned : Schedule p s target ds) :
    ∃ out, Same s out ∧ (endDrops p ds ret target).run s = .ok (ret,out) := by
  rw [endDrops_loop]
  rcases planned with legal | ⟨before,q,after,rfl,rfl,first,ref,rest⟩
  · obtain ⟨out,frame,ran⟩ := legal_loop p target ds false s quiet phase legal
    exact ⟨out,frame,by rw [bind_value ran]; rfl⟩
  · obtain ⟨mid,frame,shift⟩ := legal_prefix p (some q) before (q :: after) false s quiet phase first
    have quietMid := frame.silent quiet
    have phaseMid := frame.phase phase
    have replaced := alias_step p q mid quietMid phaseMid (ref.extends frame.fwd)
    obtain ⟨out,last,ran⟩ := legal_loop p (some q) after true mid quietMid phaseMid
      (fun d h => (rest d h).extends frame.fwd)
    refine ⟨out,frame.trans last,?_⟩
    rw [StateT.run_bind,shift,List.forIn_cons,StateT.run_bind,replaced]
    change ((forIn after true (endStep p (some q))).run mid).bind _ = _
    rw [ran]; rfl

/-- Two states agree on everything but their variable records and the
changes of the current statement, and their bindings agree in shape. -/
def Kept (s out : State) : Prop :=
  Aligned s.vars out.vars ∧ out = {s with vars := out.vars, changes := out.changes}

/-- In a quiet state outside instantiation, a block of strict and
conditional releases of legal places, already selected, keeps the shape of
every binding. -/
theorem drop_map (p : Program) (sig : FunDecl) (conditional : Place → Bool) (ps : List Place) (s : State)
    (quiet : Silent s) (phase : s.phase ≠ .inst) (legal : ∀ q ∈ ps, Legal p s q) :
    ∃ out, Kept s out ∧
      (checkBlock p sig (ps.map fun q => if conditional q then .dropIfPresent q else .drop q)).run s = .ok ((),out) := by
  induction ps generalizing s with
  | nil => exact ⟨s,⟨Aligned.refl _,rfl⟩,by simp only [List.map_nil,checkBlock_nil]; rfl⟩
  | cons q rest ih =>
    let cleared := {s with changes := .empty}
    have fresh : Extends s cleared := fun _ v seen => ⟨v,seen,rfl,rfl⟩
    obtain ⟨mid,frame,ran⟩ := same_drop p q (conditional q) cleared quiet phase
      ((legal q List.mem_cons_self).extends fresh)
    obtain ⟨out,rest',tail⟩ := ih mid (frame.silent quiet) (frame.phase phase)
      (fun a h => (legal a (List.mem_cons_of_mem _ h)).extends (fresh.trans frame.fwd))
    refine ⟨out,⟨frame.1.trans rest'.1,?_⟩,?_⟩
    · rw [rest'.2,frame.2]
    · simp only [List.map_cons,checkBlock_cons,stmt_drop]
      have clear : (modify fun st : State => {st with changes := .empty} : CheckM PUnit).run s = .ok ((),cleared) := rfl
      rw [bind_value clear,bind_value ran]
      exact tail

/-- In a quiet state outside instantiation, a block of strict and
conditional releases of legal places keeps the shape of every binding. -/
theorem drop_block (p : Program) (sig : FunDecl) (owned ds : List Place) (conditional : Place → Bool) (s : State)
    (quiet : Silent s) (phase : s.phase ≠ .inst) (legal : ∀ q ∈ owned, ds.contains q = true → Legal p s q) :
    ∃ out, Kept s out ∧ (checkBlock p sig (drops owned ds conditional)).run s = .ok ((),out) := by
  unfold drops
  exact drop_map p sig conditional _ s quiet phase fun q hq =>
    legal q (List.mem_filter.mp (mem_of_mem_outerOnly hq)).1
      (List.mem_filter.mp (mem_of_mem_outerOnly hq)).2

end MojoGrimoire.Check.TypeCleanup
