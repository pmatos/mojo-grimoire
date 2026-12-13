import MojoGrimoireProofs.Check.ElaborationOperationCleanup

/-!
Captured argument locations survive pre-call destruction for a free call
or a method. A named temporary passed by reference is checked at entry
even when its nominal parameter type normally travels by value.
-/

namespace MojoGrimoire.Check.CallBorrow

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup

/-- The argument retains this variable or the cell that holds its named temporary. -/
def capture (e : Expr) (x : Name) : Prop :=
  e = .place (.var x) ∨ ∃ value, e = .temp x value

/-- Argument forms whose location the callee still reads when it starts. -/
def retainedAtEntry (prog : Program) (param : Param) (arg : Expr) : Bool :=
  (param.conv != .owned && (arg matches .temp _ (.list .int [_]))) || (!passedByValue prog param && param.conv != .out)

/-- A visible, initialized whole variable with any non-alias access mode. -/
def wholeBinding (x : Name) (s : State) : Prop := ∃ v, visible x s = some v ∧
  (∀ origins m subs tmp, v.access ≠ .alias origins m subs tmp) ∧ v.uninit = [] ∧ v.moved = [] ∧ v.pieces = []

theorem read_whole (prog : Program) (s : State) (x : Name) (available : wholeBinding x s) :
    ∃ t, (readPlace prog (.var x)).run s = .ok (t,s) := by
  obtain ⟨v,seen,ordinary,u,m,p⟩ := available
  refine ⟨v.ty,?_⟩
  have found : s.vars.find? (·.name == x) = some v := seen
  simp [readPlace,placeTy,lookup,findVar,splitPlace,found]
  cases kind : v.access <;> first | exact False.elim (ordinary _ _ _ _ kind) | simp [requireInit,splitPlace,u,m,p,initialized]
  all_goals rfl

theorem read_capture (terms : Program) (s : State) (e : Expr) (x : Name) (direct : capture e x) (ready : wholeBinding x s) :
    (readCaptured terms e).run s = .ok ((),s) := by
  obtain ⟨ty,checked⟩ := read_whole terms s x ready
  rcases direct with rfl | ⟨value,rfl⟩ <;> simp [readCaptured]
  all_goals change ((readPlace terms (.var x)).run s).bind (fun pair => .ok ((),pair.2)) = _
  all_goals rw [checked]; rfl

/-- Each retained argument refers to a whole binding outside the pre-call release list. -/
def Borrowed (prog : Program) (params : List Param) (args : List Expr) (pre : List Place) (s : State) : Prop :=
  ∀ prm arg, (prm,arg) ∈ params.zip args → retainedAtEntry prog prm arg = true →
    ∃ x, capture arg x ∧ wholeBinding x s ∧ .var x ∉ pre

theorem borrowed_kept (prog : Program) (params : List Param) (args : List Expr) (pre : List Place) (s mid : State)
    (initial : Borrowed prog params args pre s) (released : Consumed pre s mid) : Borrowed prog params args [] mid := by
  intro prm arg paired used
  obtain ⟨x,origin,⟨v,seen,ordinary,u,m,p⟩,kept⟩ := initial prm arg paired used
  exact ⟨x,origin,⟨v,(released.keeps x kept).trans seen,ordinary,u,m,p⟩,by simp⟩

theorem reads (terms : Program) (params : List Param) (args : List Expr) (s : State)
    (present : Borrowed terms params args [] s) : (readBorrowingArgs terms params args []).run s = .ok ((),s) := by
  induction params generalizing args with
  | nil => simp [readBorrowingArgs]; rfl
  | cons p ps ih =>
    cases args with
    | nil => simp [readBorrowingArgs]; rfl
    | cons a rest =>
      have tail : Borrowed terms ps rest [] s := by
        intro prm arg mem
        exact present prm arg (List.mem_cons_of_mem _ mem)
      have next := ih rest tail
      simp only [readBorrowingArgs,List.zip_cons_cons,List.forIn_cons,List.isEmpty_nil,ite_true,pure_bind] at next ⊢
      conv =>
        lhs
        pattern (ite _ _ _)
        change (ite (retainedAtEntry terms p a = true) _ _)
      by_cases uses : retainedAtEntry terms p a = true
      · obtain ⟨x,origin,ready,_⟩ := present p a List.mem_cons_self uses
        have read := read_capture terms s a x origin ready
        simp only [ite_eq_left uses,bind_assoc,pure_bind,StateT.run_bind,read]
        exact next
      · simp only [ite_eq_right uses,pure_bind]
        exact next

theorem call_pre (terms : Program) (s : State) (f : Name) (args : List Expr) (sig : Signature)
    (pre : List Place) (callee : callSig terms f = .ok sig) (ready : Available pre s) (phase : s.phase ≠ .inst)
    (borrows : Borrowed terms sig.params args pre s) :
    ∃ out, Consumed pre s out ∧ (checkPreCall terms (.call f args) pre).run s = .ok ((),out) := by
  cases pre with
  | nil => exact ⟨s,.done s,by simp [checkPreCall]; rfl⟩
  | cons q qs =>
    obtain ⟨out,frame,ended⟩ := end_roots terms s (q :: qs) .noneType none ready.2 ready.1 phase
    obtain check := reads terms sig.params args out (borrowed_kept terms sig.params args _ s out borrows frame)
    refine ⟨out,frame,?_⟩
    simp only [checkPreCall,List.isEmpty_cons,Bool.false_eq_true,ite_false,ite_true,callee,StateT.run_bind,ended]
    exact check

theorem same_type {ps : List Place} {s out : State} (frame : Consumed ps s out) (y : Name) :
    (visible y out).map VarState.ty = (visible y s).map VarState.ty := by
  induction frame with
  | done => rfl
  | @next x ty held touched before after s rest out skip shape tail ih =>
    rw [ih]
    by_cases same : x = y
    · subst y
      have absent : before.find? (·.name == x) = none := by simpa using skip
      simp [visible,shape,readable,vacant,absent]
    · rw [visible_other s x y ty held touched before after (Ne.symm same) shape]

theorem method_pre (terms : Program) (s : State) (x method : Name) (args : List Expr) (sig : Signature)
    (ty : Ty) (pre : List Place) (receiver : (visible x s).map VarState.ty = some ty)
    (callee : methodSig terms ty method args.length = .ok sig) (ready : Available pre s) (phase : s.phase ≠ .inst)
    (borrows : Borrowed terms sig.allParams (.place (.var x) :: args) pre s) :
    ∃ out, Consumed pre s out ∧ (checkPreCall terms (.method (.var x) method args) pre).run s = .ok ((),out) := by
  cases pre with
  | nil => exact ⟨s,.done s,by simp [checkPreCall]; rfl⟩
  | cons q qs =>
    obtain ⟨out,frame,ended⟩ := end_roots terms s (q :: qs) .noneType none ready.2 ready.1 phase
    obtain check := reads terms sig.allParams (.place (.var x) :: args) out (borrowed_kept _ _ _ _ s out borrows frame)
    obtain ⟨v,seen,equal⟩ := Option.map_eq_some_iff.mp ((same_type frame x).trans receiver)
    have typed : (placeTy terms (.var x)).run out = .ok (ty,out) := by
      rw [placeTy,StateT.run_bind,lookup_visible x out v seen]
      exact congrArg (fun t => Except.ok (t,out)) equal
    refine ⟨out,frame,?_⟩
    simp only [checkPreCall,List.isEmpty_cons,Bool.false_eq_true,ite_false,ite_true,StateT.run_bind,ended]
    change (do let ty ← placeTy terms (.var x); if let .ok result := methodSig terms ty method args.length then readBorrowingArgs terms result.allParams (.place (.var x) :: args) [] : CheckM Unit).run out = _
    rw [StateT.run_bind,typed]
    dsimp only [bind,Except.bind]
    rw [callee]
    exact check

end MojoGrimoire.Check.CallBorrow
