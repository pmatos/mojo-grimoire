import MojoGrimoireProofs.Soundness.ListMethodCheck
import MojoGrimoireProofs.Soundness.ScalarSimple

/-! A list change calls its method with the built-in signature, which has
no reference origin. A direct list change preserves the local bindings. A `pop`
initializer also introduces a scalar local of the method's element type. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The built-in signature of a list mutation: its receiver is a list
local, and it has no reference origin. -/
theorem ListMutation.signature {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t : Ty}
    (typed : ListMutation prog strict vars e t) :
    ∃ x name args u sig, e = .method (.var x) name args ∧ ListReceiver strict vars x u ∧
      methodSig prog (.list u) name args.length = .ok sig ∧ sig.origin = none := by
  cases typed with
  | append receiver _ => exact ⟨_, _, _, _, _, rfl, receiver, Check.methodSig_append prog _ _, rfl⟩
  | popLast receiver => exact ⟨_, _, _, _, _, rfl, receiver, Check.methodSig_pop prog _ _, rfl⟩
  | popIndex receiver _ => exact ⟨_, _, _, _, _, rfl, receiver, Check.methodSig_pop prog _ _, rfl⟩

/-- A list change is a value that the program writes, and no literal. -/
theorem ListMutation.plain {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t : Ty}
    (typed : ListMutation prog strict vars e t) : PlainValue e ∧ NoLiteral e := by
  cases typed <;> exact ⟨⟨nofun, by simp [takesValue, Expr.asTransfer]⟩, nofun⟩

/-- The value of a list change has a type that converts to no other. -/
theorem ListMutation.fixed {prog : Program} {strict : Prop} {vars : List VarState} {e : Expr} {t : Ty}
    (typed : ListMutation prog strict vars e t) : ScalarCheck.fixedTy t = true := by
  cases typed with
  | append => rfl
  | popLast receiver | popIndex receiver _ =>
    obtain ⟨_, _, _, _, elem, _⟩ := receiver
    rcases elem with rfl | rfl <;> rfl

/-- A checked list mutation never returns a reference, because the
corresponding built-in list method has no origin. -/
theorem ListMutation.tempOrigin {prog : Program} {s : Check.State} {e : Expr} {t : Ty}
    (typed : ListMutation prog (Strict s) s.vars e t) :
    CheckReads (tempOrigin prog false e) s (· = false) := by
  intro c flag s' ok
  obtain ⟨x, name, args, u, sig, rfl, receiver, known, origin⟩ := typed.signature
  obtain ⟨_, found, _, list, _, _⟩ := receiver
  rw [Check.tempOrigin_listMethod (s := {s with changes := c}) found list known origin] at ok
  cases ok
  exact ⟨rfl, rfl⟩

/-- A list method that is checked for its effect preserves the checker
frame and supplies the checked mutation. -/
theorem checkedListMutationStmt {prog : Program} {s : Check.State} {fd : FunDecl}
    {x name : Name} {args : List Expr}
    (list : ∀ v, s.vars.find? (·.name == x) = some v → ∃ u sig, v.ty = .list u ∧
      methodSig prog (.list u) name args.length = .ok sig ∧ sig.origin = none)
    (checked : CheckReads (checkExprAs prog true (.method (.var x) name args)) s
      (ListMutation prog (Strict s) s.vars (.method (.var x) name args))) :
    CheckReads (checkStmt prog fd (.expr (.method (.var x) name args))) s
      (fun _ => ∃ t, ListMutation prog (Strict s) s.vars (.method (.var x) name args) t) := by
  intro c a s' ok
  rw [Check.checkStmt_expr, Check.checkSimple_methodExpr (s := {s with changes := c}) fd list] at ok
  refine CheckReads.bind (Q := fun _ => ∃ t, ListMutation prog (Strict s) s.vars (.method (.var x) name args) t)
    checked (fun t mutation => ?_) c a s' ok
  apply CheckReads.bind mutation.tempOrigin
  rintro _ rfl
  exact CheckReads.pure _ ⟨t, mutation⟩


/-- A local initialized by the result of a list mutation has the
method's result type. -/
theorem checkedListMutationInit {prog : Program} {s : Check.State} {x name : Name} {args : List Expr}
    (target : Ty) {asRef : Bool}
    (checked : CheckReads (checkExprAs prog asRef (.method (.var x) name args)) (booked s ⟨s.slotted, s.slotFrom, false, s.owed⟩)
      (ListMutation prog (Strict s) s.vars (.method (.var x) name args)))
    (plain : holdsPointer target = false) :
    CheckReads (checkInitValue prog target (.method (.var x) name args)
      (checkExprAs prog asRef (.method (.var x) name args))) s
      (fun _ => ListMutation prog (Strict s) s.vars (.method (.var x) name args) target) := by
  unfold checkInitValue
  apply CheckReads.bind (ScalarCheck.convertLiteral_reads prog _ _ s)
  intro _ _
  refine CheckReads.bind (P := fun _ => ListMutation prog (Strict s) s.vars (.method (.var x) name args) target) ?_
    fun _ typed => (ScalarCheck.convertPointerReads plain _ s).weaken fun _ _ => typed
  exact ScalarCheck.standingReads (CheckReads.typedFirst _
    (CheckReads.catchAll (CheckReads.copyLast (ScalarCheck.resultCopyRetry .call target
      (fun r => if r = true then checkExprAs prog true (.method (.var x) name args)
        else checkExprAs prog asRef (.method (.var x) name args)) _ (fun _ typed => ScalarCheck.fixedIn_call rfl typed.fixed) checked))
      fun err => by split <;> exact CheckReads.fail _))

/-- The runtime value of a pop used to initialize a scalar can populate
the destination, while the list root and frame reflect the method. -/
theorem ListMutation.evalLocal {prog : Program} {strict : Prop} {vars : List VarState} {env m e t fuel}
    (typed : ListMutation prog strict vars e t) (live : strict)
    (scalar : t = .int ∨ t = .bool)
    (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel) :
    Executes (evalExpr prog fuel env e true) m
      (fun w store => LocalValue t w ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  rw [PlainValue.standing typed.plain.1 typed.plain.2 prog fuel env]
  refine (typed.value live frame calls).weaken ?_
  rintro w store ⟨valued, after, localEffect⟩
  refine ⟨.scalar (valued.scalar scalar), after, localEffect⟩


/-- A list variable may be declared before it receives a value. The
declaration adds a fresh slot that starts uninitialized. -/
theorem checkedBlankListDecl {prog : Program} {sig : FunDecl} {s s' : Check.State}
    {x : Name} {u : Ty} {res : Ty} (reached : s.phantom = false) (named : x ≠ "_")
    (elem : u = .int ∨ u = .bool)
    (ok : (checkSimple prog sig (.decl x (.list u) none)).run s = .ok ((), s')) :
    (Strict s → RunsStmt prog res s.vars s'.vars true (.decl x (.list u) none)) ∧
      (∀ v ∈ s.vars, v.name ≠ x) ∧
      s' = {s with vars := scalarLocal x (.list u) false :: s.vars, changes := s'.changes} := by
  obtain ⟨fresh, _, state⟩ :=
    checkedDecl (Q := fun _ => True) reached named (list_visible prog elem) (list_declarable prog elem) rfl rfl
      (by rcases elem with rfl | rfl <;> rfl) (by simp) (by simp) ok
  refine ⟨fun _ => ?_, fresh, state⟩
  rw [state]
  exact RunsStmt.declare named fresh (.inr ⟨u, rfl, elem⟩) nofun nofun

/-- A declaration initialized by a list method retains the mutation
and binds a new local to the method's scalar result. -/
theorem checkedListMutationDecl {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {x recv name : Name} {args : List Expr} {t res : Ty} (reached : s.phantom = false) (named : x ≠ "_")
    (scalar : t = .int ∨ t = .bool)
    (checked : CheckReads (checkExprAs prog false (.method (.var recv) name args)) (booked s ⟨s.slotted, s.slotFrom, false, s.owed⟩)
      (ListMutation prog (Strict s) s.vars (.method (.var recv) name args)))
    (ok : (checkSimple prog fd (.decl x t (some (.method (.var recv) name args)))).run s = .ok ((), s')) :
    (Strict s → RunsStmt prog res s.vars s'.vars true (.decl x t (some (.method (.var recv) name args)))) ∧
      (∀ v ∈ s.vars, v.name ≠ x) ∧ s' = {s with vars := scalarLocal x t true :: s.vars, changes := s'.changes} := by
  have method := checkedListMutationInit t checked (by rcases scalar with rfl | rfl <;> rfl)
  obtain ⟨fresh, init, state⟩ := checkedDecl (Q := fun e => ListMutation prog (Strict s) s.vars e t)
    reached named (ScalarStmtCheck.scalar_visible prog scalar) (ScalarStmtCheck.scalar_declarable prog scalar)
    (by rcases scalar with rfl | rfl <;> rfl) (by rcases scalar with rfl | rfl <;> rfl) (by rcases scalar with rfl | rfl <;> rfl) (by rintro _ ⟨⟩ typed; cases typed <;> rfl)
    (by rintro _ ⟨⟩; exact method) ok
  refine ⟨fun live => ?_, fresh, state⟩
  rw [state]
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  apply (execLocalDecl named frame fresh (.inl scalar) (by rintro _ ⟨⟩; exact (init _ rfl).plain.1)
      (fun _ eq n hn => (init _ eq).evalLocal live scalar frame (calls.mono hn))
    false).weaken
  rintro _ store ⟨⟨_, rfl⟩, after, localEffect⟩
  exact ScopePost.decl after localEffect


/-- A blank declaration extends the source context with a fresh
uninitialized list local. -/
theorem checkedBlankListDeclStmt {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L R : List Name} {P : List (Name × Ty)} {x : Name} {u res : Ty}
    (reached : s.phantom = false) (locals : ScalarVars L R P s.vars) (ordinary : isTempName x = false) (named : x ≠ "_")
    (notP : P.lookup x = none) (inL : x ∈ L) (notR : x ∉ R) (elem : u = .int ∨ u = .bool)
    (ok : (checkSimple prog fd (.decl x (.list u) none)).run s = .ok ((), s')) :
    CheckedScalarStmt prog L R P res (.decl x (.list u) none) s s' := by
  obtain ⟨run, fresh, state⟩ := checkedBlankListDecl (res := res) reached named elem ok
  rw [state] at run ⊢
  refine ⟨fun strict => ?_, fun _ => BlockChanges.declare _ _,
    locals.push fresh ordinary notP notR (.inr ⟨inL, u, rfl, elem⟩), by simp [falls], rfl, rfl⟩
  change RunsStmt prog res s.vars _ s.live _
  rw [strict.1]
  exact run strict

/-- A pop initializer both changes the list and introduces its scalar
result as a fresh local in the suffix's context. -/
theorem checkedPopDeclStmt {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L R : List Name} {P : List (Name × Ty)} {x recv name : Name} {t res : Ty} {args : List Expr}
    (reached : s.phantom = false) (locals : ScalarVars L R P s.vars) (ordinary : isTempName x = false) (named : x ≠ "_")
    (notP : P.lookup x = none) (out : x ∉ L) (notR : x ∉ R) (scalar : t = .int ∨ t = .bool)
    (checked : CheckReads (checkExprAs prog false (.method (.var recv) name args)) (booked s ⟨s.slotted, s.slotFrom, false, s.owed⟩)
      (ListMutation prog (Strict s) s.vars (.method (.var recv) name args)))
    (ok : (checkSimple prog fd (.decl x t (some (.method (.var recv) name args)))).run s = .ok ((), s')) :
    CheckedScalarStmt prog L R P res (.decl x t (some (.method (.var recv) name args))) s s' := by
  obtain ⟨run, fresh, state⟩ := checkedListMutationDecl (res := res) reached named scalar checked ok
  rw [state] at run ⊢
  refine ⟨fun strict => ?_, fun _ => BlockChanges.declare _ _,
    locals.declare fresh ordinary notP out notR scalar, by simp [falls], rfl, rfl⟩
  change RunsStmt prog res s.vars _ s.live _
  rw [strict.1]
  exact run strict


/-- The list that a mutation of the fragment changes is no parameter of a
struct type. -/
theorem opListMutation_notParam {prog : Program} {L R : List Name} {P : List (Name × Ty)} {x name : Name}
    {args : List Expr} (h : opListMutation prog L R P (.method (.var x) name args) = true) : P.lookup x = none := by
  unfold opListMutation at h
  split at h
  · next eq =>
    cases eq
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact h.1.1.2
  · unfold opListPop at h
    split at h
    · next eq =>
      cases eq
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      exact h.2
    · next eq =>
      cases eq
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      exact h.1.1.2
    · cases h

/-- A list mutation statement runs safely when its checker accepts it
on a live path, and updates no checker binding. -/
theorem checkedOpListMutationStmt {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L R : List Name} {P : List (Name × Ty)} {e : Expr} {res : Ty}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars)
    (h : opListMutation prog L R P e = true) (check : (checkStmt prog fd (.expr e)).run s = .ok ((), s')) :
    CheckedScalarStmt prog L R P res (.expr e) s s' := by
  obtain ⟨x, name, args, rfl, inL, kind, -⟩ := opListMutation_args h
  have notP := opListMutation_notParam h
  obtain ⟨state, _, typed⟩ := checkedListMutationStmt (fun v found => by
      have nameV : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      obtain ⟨_, u, list, _⟩ :=
        locals.access.list (List.mem_of_find?_eq_some found) (nameV ▸ inL) (by rwa [nameV])
      rcases kind with rfl | rfl
      · exact ⟨u, _, list, Check.methodSig_append prog u _, rfl⟩
      · exact ⟨u, _, list, Check.methodSig_pop prog u _, rfl⟩)
    (checkedOpListMutation mode fragment locals h true) s.changes () s' check
  rw [state]
  exact .ofScope locals rfl (fun live => RunsStmt.listMutation typed live) (ScalarChanges.unchanged _) rfl rfl rfl

end MojoGrimoire.Soundness
