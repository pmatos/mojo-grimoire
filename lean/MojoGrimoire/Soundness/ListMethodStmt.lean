import MojoGrimoire.Soundness.ListMethodCheck
import MojoGrimoire.Soundness.ScalarSimple

/-! A direct list change preserves the local bindings. A `pop`
initializer also introduces a scalar local of the method's element type. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A checked list mutation never returns a reference, because the
corresponding built-in list method has no origin. -/
theorem ListMutation.tempOrigin {prog : Program} {s : Check.State} {e : Expr} {t : Ty}
    (typed : ListMutation prog (Strict s) s.vars e t) :
    CheckReads (tempOrigin prog false e) s (· = false) := by
  intro c flag s' ok
  have finish {x name : Name} {args : List Expr} {u : Ty} {sig : Signature}
      (receiver : ListReceiver (Strict s) s.vars x u)
      (known : methodSig prog (.list u) name args.length = .ok sig) (origin : sig.origin = none)
      (passes : (Check.tempOrigin prog false (.method (.var x) name args)).run {s with changes := c} = .ok (flag, s')) :
      s' = {s with changes := s'.changes} ∧ flag = false := by
    obtain ⟨_, found, list, _, _⟩ := receiver
    rw [Check.tempOrigin_listMethod (s := {s with changes := c}) found list known origin] at passes
    cases passes
    exact ⟨rfl, rfl⟩
  cases typed with
  | @append x e u receiver _ =>
    let sig : Signature := ⟨some ⟨.mutable, "self", .list u⟩, [⟨.owned, "value", u⟩], .noneType, none, false⟩
    exact finish (sig := sig) receiver rfl rfl ok
  | @popLast x u receiver =>
    let sig : Signature := ⟨some ⟨.mutable, "self", .list t⟩, [], t, none, true⟩
    exact finish (sig := sig) receiver rfl rfl ok
  | @popIndex x i u receiver _ =>
    let sig : Signature := ⟨some ⟨.mutable, "self", .list t⟩, [⟨.read, "i", .int⟩], t, none, true⟩
    exact finish (sig := sig) receiver rfl rfl ok

/-- A list method that is checked for its effect preserves the checker
frame and supplies the checked mutation. -/
theorem checkedListMutationStmt {prog : Program} {s : Check.State} {fd : FunDecl}
    {x name : Name} {args : List Expr}
    (checked : CheckReads (checkExprAs prog false (.method (.var x) name args)) s
      (ListMutation prog (Strict s) s.vars (.method (.var x) name args))) :
    CheckReads (checkStmt prog fd (.expr (.method (.var x) name args))) s
      (fun _ => ∃ t, ListMutation prog (Strict s) s.vars (.method (.var x) name args) t) := by
  rw [Check.checkStmt_expr, Check.checkSimple_methodExpr]
  apply CheckReads.bind checked
  intro t mutation
  apply CheckReads.bind mutation.tempOrigin
  rintro _ rfl
  exact CheckReads.pure _ ⟨t, mutation⟩


/-- A local initialized by the result of a list mutation has the
method's result type. -/
theorem checkedListMutationInit {prog : Program} {s : Check.State} {x name : Name} {args : List Expr}
    (target : Ty)
    (checked : CheckReads (checkExprAs prog false (.method (.var x) name args)) s
      (ListMutation prog (Strict s) s.vars (.method (.var x) name args))) :
    CheckReads (checkInitValue prog target (.method (.var x) name args)
      (checkExpr prog (.method (.var x) name args))) s
      (fun _ => ListMutation prog (Strict s) s.vars (.method (.var x) name args) target) := by
  rw [Check.checkInitValue_method]
  exact CheckReads.typedFirst _ (CheckReads.copyLast (ScalarCheck.resultCopyRetry .call target _ _ checked))

/-- The runtime value of a pop used to initialize a scalar can populate
the destination, while the list root and frame reflect the method. -/
theorem ListMutation.evalLocal {prog : Program} {strict : Prop} {vars : List VarState} {env m e t fuel}
    (typed : ListMutation prog strict vars e t) (live : strict)
    (scalar : t = .int ∨ t = .bool)
    (frame : ScalarFrame prog m.store vars env) (calls : SafeCalls prog fuel) :
    Executes (evalExpr prog fuel env e) m
      (fun w store => LocalValue t w ∧ ScalarFrame prog store vars env ∧ Confined env env m.store store) := by
  refine (typed.value live frame calls).weaken ?_
  rintro w store ⟨valued, after, localEffect⟩
  refine ⟨.scalar (valued.scalar scalar), after, localEffect⟩


/-- A list variable may be declared before it receives a value. The
declaration adds a fresh slot that starts uninitialized. -/
theorem checkedBlankListDecl {prog : Program} {sig : FunDecl} {s s' : Check.State}
    {x : Name} {u : Ty} {res : Ty}
    (elem : u = .int ∨ u = .bool)
    (ok : (checkSimple prog sig (.decl x (.list u) none)).run s = .ok ((), s')) :
    (Strict s → RunsStmt prog res s.vars s'.vars true (.decl x (.list u) none)) ∧
      (∀ v ∈ s.vars, v.name ≠ x) ∧
      s' = {s with vars := scalarLocal x (.list u) false :: s.vars, changes := s'.changes} := by
  have visible : rejectTypeName prog (.list u) = pure () := by rcases elem with rfl | rfl <;> rfl
  have decl : declarableTy prog (.list u) = true := by rcases elem with rfl | rfl <;> rfl
  obtain ⟨fresh, _, state⟩ := checkedDecl (Q := fun _ => True) visible decl (by simp) ok
  refine ⟨fun _ => ?_, fresh, state⟩
  rw [state]
  exact RunsStmt.declare fresh (.inr ⟨u, rfl, elem⟩) (by simp)

/-- A declaration initialized by a list method retains the mutation
and binds a new local to the method's scalar result. -/
theorem checkedListMutationDecl {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {x recv name : Name} {args : List Expr} {t res : Ty}
    (scalar : t = .int ∨ t = .bool)
    (checked : CheckReads (checkExprAs prog false (.method (.var recv) name args)) s
      (ListMutation prog (Strict s) s.vars (.method (.var recv) name args)))
    (ok : (checkSimple prog fd (.decl x t (some (.method (.var recv) name args)))).run s = .ok ((), s')) :
    (Strict s → RunsStmt prog res s.vars s'.vars true (.decl x t (some (.method (.var recv) name args)))) ∧
      (∀ v ∈ s.vars, v.name ≠ x) ∧ s' = {s with vars := scalarLocal x t true :: s.vars, changes := s'.changes} := by
  have method := checkedListMutationInit t checked
  obtain ⟨fresh, init, state⟩ := checkedDecl (Q := fun e => ListMutation prog (Strict s) s.vars e t)
    (ScalarStmtCheck.scalar_visible prog scalar) (ScalarStmtCheck.scalar_declarable prog scalar)
    (by rintro _ ⟨⟩; exact method) ok
  refine ⟨fun live => ?_, fresh, state⟩
  rw [state]
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  apply (execLocalDecl frame fresh (.inl scalar) (fun _ eq n hn => (init _ eq).evalLocal live scalar frame (calls.mono hn))
    false).weaken
  rintro _ store ⟨⟨_, rfl⟩, after, localEffect⟩
  exact ScopePost.decl after localEffect


/-- A blank declaration extends the source context with a fresh
uninitialized list local. -/
theorem checkedBlankListDeclStmt {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L : List Name} {P : List (Name × Ty)} {x : Name} {u res : Ty}
    (locals : ScalarVars L P s.vars) (ordinary : isTempName x = false)
    (notP : P.lookup x = none) (inL : x ∈ L) (elem : u = .int ∨ u = .bool)
    (ok : (checkSimple prog fd (.decl x (.list u) none)).run s = .ok ((), s')) :
    CheckedScalarStmt prog L P res (.decl x (.list u) none) s s' := by
  obtain ⟨run, fresh, state⟩ := checkedBlankListDecl (res := res) elem ok
  rw [state] at run ⊢
  refine ⟨fun strict => ?_, fun _ => BlockChanges.declare _ _,
    locals.push fresh ordinary notP (.inr ⟨inL, u, rfl, elem⟩), by simp [falls], rfl, rfl⟩
  change RunsStmt prog res s.vars _ s.live _
  rw [strict.1]
  exact run strict

/-- A pop initializer both changes the list and introduces its scalar
result as a fresh local in the suffix's context. -/
theorem checkedPopDeclStmt {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L : List Name} {P : List (Name × Ty)} {x recv name : Name} {t res : Ty} {args : List Expr}
    (locals : ScalarVars L P s.vars) (ordinary : isTempName x = false)
    (notP : P.lookup x = none) (out : x ∉ L) (scalar : t = .int ∨ t = .bool)
    (checked : CheckReads (checkExprAs prog false (.method (.var recv) name args)) s
      (ListMutation prog (Strict s) s.vars (.method (.var recv) name args)))
    (ok : (checkSimple prog fd (.decl x t (some (.method (.var recv) name args)))).run s = .ok ((), s')) :
    CheckedScalarStmt prog L P res (.decl x t (some (.method (.var recv) name args))) s s' := by
  obtain ⟨run, fresh, state⟩ := checkedListMutationDecl (res := res) scalar checked ok
  rw [state] at run ⊢
  refine ⟨fun strict => ?_, fun _ => BlockChanges.declare _ _,
    locals.declare fresh ordinary notP out scalar, by simp [falls], rfl, rfl⟩
  change RunsStmt prog res s.vars _ s.live _
  rw [strict.1]
  exact run strict


/-- A list mutation statement runs safely when its checker accepts it
on a live path, and updates no checker binding. -/
theorem checkedOpListMutationStmt {prog : Program} {fd : FunDecl} {s s' : Check.State}
    {L : List Name} {P : List (Name × Ty)} {e : Expr} {res : Ty}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L P s.vars)
    (h : opListMutation prog L P e = true) (check : (checkStmt prog fd (.expr e)).run s = .ok ((), s')) :
    CheckedScalarStmt prog L P res (.expr e) s s' := by
  obtain ⟨x, name, args, rfl, -, -, -⟩ := opListMutation_args h
  obtain ⟨state, _, typed⟩ := checkedListMutationStmt (checkedOpListMutation mode fragment locals h)
    s.changes () s' check
  rw [state]
  exact .ofScope locals rfl (fun live => RunsStmt.listMutation typed live) (ScalarChanges.unchanged _) rfl rfl rfl

end MojoGrimoire.Soundness
