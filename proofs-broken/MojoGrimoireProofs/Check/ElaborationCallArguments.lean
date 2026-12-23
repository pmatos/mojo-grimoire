import MojoGrimoireProofs.Check.ArgCases
import MojoGrimoireProofs.Check.ArgOrderFacts
import MojoGrimoireProofs.Check.ElaborationCallState

/-!
A reachable successful pass of a named, non-alias argument reads a whole
value. Every ordinary parameter convention preserves the state while
checking that operand, including mutable and reference parameters.
-/

namespace MojoGrimoire.Check.CallInput

open MojoGrimoire.Core MojoGrimoire.Elab SlotPreservation ElaborationFrame RootCleanup CallBorrow CallLive

theorem read_success (prog : Program) (s mid : State) (x : Name) (v : VarState) (t : Ty)
    (seen : visible x s = some v) (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp)
    (phase : s.phase = .flow) (reachable : s.live = true) (check : (readPlace prog (.var x)).run s = .ok (t,mid)) :
    mid = s ∧ wholeBinding x s := by
  rw [read_root_verdict prog s x v seen plain phase reachable] at check
  split at check
  · rename_i h
    obtain ⟨u,m,p⟩ := (whole_read_iff _ _ _).mp h
    injection check with same
    exact ⟨(congrArg Prod.snd same).symm, v,seen,plain,u,m,p⟩
  · contradiction

theorem called_named_arg (p : Program) (s out : State) (x : Name) (prm : Param) (fit : Fit) (f : Name)
    (v : VarState) (checked : (passPlace p fit f prm.conv prm.ty (.var x)).run s = .ok ((),out))
    (seen : visible x s = some v) (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp)
    (phase : s.phase = .flow) (reachable : s.live = true) :
    wholeBinding x s := by
  cases mode : prm.conv <;> simp only [passPlace,mode] at checked
  case read | ref | mutable =>
    obtain ⟨t,mid,read,_⟩ := bind_success checked
    exact (read_success p s mid x v t seen plain phase reachable read).2
  case owned | deinit =>
    obtain ⟨t,mid,copy,_⟩ := bind_success checked
    unfold copyPlace at copy
    obtain ⟨u,inner,read,_⟩ := bind_success copy
    exact (read_success p s inner x v u seen plain phase reachable read).2
  all_goals contradiction

theorem readonly_expect (fit : Fit) (t u : Ty) : ReadOnly (expectArg fit t u) := by
  unfold expectArg
  split <;> first | apply Preserves.pure | apply Preserves.throw

theorem readonly_implicit (p : Program) (t : Ty) : ReadOnly (requireImplicitCopy p t) := by
  unfold requireImplicitCopy
  apply Preserves.get.bind
  intro s
  split <;> first | apply Preserves.pure | apply Preserves.throw

/-- Every successful pass of a directly named non-alias variable reads its whole value and preserves its starting state. -/
theorem pass_state (p : Program) (s out : State) (x : Name) (prm : Param) (fit : Fit) (f : Name)
    (v : VarState) (seen : visible x s = some v) (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp)
    (phase : s.phase = .flow) (reachable : s.live = true)
    (checked : (passPlace p fit f prm.conv prm.ty (.var x)).run s = .ok ((),out)) : out = s ∧ wholeBinding x s := by
  have initialized := called_named_arg p s out x prm fit f v checked seen plain phase reachable
  obtain ⟨t,read⟩ := read_whole p s x initialized
  refine ⟨?_,initialized⟩
  cases mode : prm.conv <;> simp only [passPlace,mode] at checked
  case read | ref =>
    rw [StateT.run_bind,read] at checked
    exact readonly_expect fit _ _ s out _ checked
  case mutable =>
    rw [StateT.run_bind,read] at checked
    exact ((readonly_mutable x fit).bind (fun _ => readonly_expect fit _ _)) s out _ checked
  case owned | deinit =>
    have inner : (copyPlace p (.var x)).run s = (do requireImplicitCopy p t; pure t : CheckM Ty).run s := by
      unfold copyPlace; rw [StateT.run_bind,read]; rfl
    obtain ⟨u,mid,copy,expect⟩ := bind_success checked
    rw [inner] at copy
    exact (readonly_expect fit _ _ mid out _ expect).trans (((readonly_implicit p t).bind fun _ => Preserves.pure t) s mid u copy)
  all_goals contradiction

/-- A checked named operand returns its single location and the current change mark. -/
theorem arg_state (p : Program) (s out : State) (x : Name) (prm : Param) (fit : Fit) (f : Name) (load : ArgLoad)
    (v : VarState) (seen : visible x s = some v) (plain : ∀ os m sub tmp, v.access ≠ .alias os m sub tmp)
    (phase : s.phase = .flow) (reachable : s.live = true) (marked : List Place × Nat)
    (checked : (checkArg p fit f prm load (.place (.var x))).run s = .ok (marked,out)) :
    out = s ∧ wholeBinding x s ∧ marked = ([.var x],s.changes.length) := by
  have indices : checkIndices p (.var x) = pure () := checkIndices_var p x
  have elem : intElemBool p (.var x) = pure false := rfl
  rw [checkArg_place] at checked
  simp only [indices, elem, pure_bind, reduceCtorEq, ite_false] at checked
  split at checked
  all_goals
    obtain ⟨_,mid,passed,marking⟩ := bind_success checked
    obtain ⟨sameMid,ready⟩ := pass_state p s mid x prm fit f v seen plain phase reachable passed
    subst mid
    change Except.ok (ε := CheckError) (([Place.var x],s.changes.length),s) = .ok (marked,out) at marking
    injection marking with same
    exact ⟨(congrArg Prod.snd same).symm,ready,(congrArg Prod.fst same).symm⟩

/-- The real recursive argument check reads every input and produces its original position in the change history. -/
theorem args_state (p : Program) (s out : State) (params : List Param) (xs : List Name) (fit : Fit) (f : Name)
    (load : ArgLoad) (n m : Nat) (phase : s.phase = .flow) (reachable : s.live = true)
    (scope : ∀ x ∈ xs, ordinary x s) (done : List (List Place × Nat))
    (checked : (checkArgs p fit f load params (places xs) n m).run s = .ok (done,out)) :
    out = s ∧ done = marks xs s.changes.length ∧ ∀ x ∈ xs, wholeBinding x s := by
  induction params generalizing xs done with
  | nil =>
    cases xs with
    | nil =>
      simp only [places,List.map_nil,checkArgs] at checked
      change Except.ok (ε := CheckError) ([],s) = .ok (done,out) at checked
      injection checked with eq
      exact ⟨(congrArg Prod.snd eq).symm,(congrArg Prod.fst eq).symm,by simp⟩
    | cons => simp only [places,List.map_cons,checkArgs] at checked; contradiction
  | cons prm params ih =>
    cases xs with
    | nil => simp only [places,List.map_nil,checkArgs] at checked; contradiction
    | cons x xs =>
      simp only [places,List.map_cons,checkArgs,argChecked_place] at checked
      obtain ⟨mark,mid,arg,rest⟩ := bind_success checked
      obtain ⟨v,seen,plain⟩ := scope x List.mem_cons_self
      obtain ⟨stable,available,shape⟩ := arg_state p s mid x prm fit f load v seen plain phase reachable mark
        (checkArg_alone arg)
      subst mid
      obtain ⟨tail,last,checkedTail,joined⟩ := bind_success rest
      change Except.ok (ε := CheckError) (mark :: tail,last) = .ok (done,out) at joined
      injection joined with pair
      have lastOut := congrArg Prod.snd pair
      change last = out at lastOut
      subst last
      obtain ⟨unchanged,tailShape,more⟩ := ih xs (fun y h => scope y (List.mem_cons_of_mem _ h)) tail checkedTail
      refine ⟨unchanged,?_ ,fun y h => (List.mem_cons.mp h).elim (fun eq => eq ▸ available) (more y)⟩
      have allMarks := (congrArg Prod.fst pair).symm
      change done = mark :: tail at allMarks
      rw [allMarks,shape,tailShape]
      rfl

end MojoGrimoire.Check.CallInput
