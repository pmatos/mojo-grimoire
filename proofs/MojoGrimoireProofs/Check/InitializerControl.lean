import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Check.InitializerAssign
import MojoGrimoireProofs.Check.KeepNames
import MojoGrimoireProofs.Check.PartLists

/-!
The control-flow cases used when validating an initializer. The scope
rule isolates the block before local cleanup. The loop rule exposes
both passes when validation revisits a changed head.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core CallInput TypeCleanup

variable {prog : Program} {fd : FunDecl} {s last : State} {c : Expr} {yes no body : List Stmt}

/-- A condition validates its expression and requires a Boolean. -/
theorem checkCond_eq (prog : Program) (c : Expr) :
    checkCond prog c = (do
      let t ← checkExpr prog c
      if c matches .unary .truth _ then rejectFolded
      expect .bool t) := rfl

/-- No additional bindings means no local cleanup at scope exit. -/
theorem checkScope_block (ok : (checkScope prog fd body).run s = .ok ((), last)) :
    ∃ mid, (checkBlock prog fd body).run s = .ok ((), mid) ∧
      last.live = mid.live ∧ (mid.vars.length = s.vars.length → last = mid) := by
  rw [checkScope, bind_value (show (get : CheckM State).run s = .ok (s, s) from rfl)] at ok
  obtain ⟨⟨⟩, mid, ran, done⟩ := bind_success ok
  refine ⟨mid, ran, ?_⟩
  rw [endScope, bind_value (show (get : CheckM State).run mid = .ok (mid, mid) from rfl)] at done
  dsimp only at done
  constructor
  · split at done
    · obtain ⟨_, _, _, set⟩ := bind_success done
      cases set
      rfl
    · simp [StateT.run_set] at done
      cases done
      rfl
  intro len
  split at done <;>
    simp [len, StateT.run_set, List.filter_eq_self.mpr] at done <;>
    cases done <;> rfl

/-- Only an arm that can reach the join contributes its pending paths. -/
theorem joinStates_deadLeft {a b : State} (dead : a.live = false) : joinStates a b = b := by
  simp [joinStates, dead]

theorem joinStates_deadRight {a b : State} (alive : a.live = true) (dead : b.live = false) :
    joinStates a b = a := by
  simp [joinStates, alive, dead]

/-- Joining identical parameters changes only the final receiver record. -/
theorem join_last (merge : VarState → VarState → VarState) (same : ∀ a, merge a a = a)
    (vs : List VarState) (v w : VarState) :
    (vs ++ [v]).zipWith merge (vs ++ [w]) = vs ++ [merge v w] := by
  induction vs with
  | nil => rfl
  | cons a rest ih => simp only [List.cons_append, List.zipWith_cons_cons, same, ih]

/-- Branches combine the pending paths as well as the held parts. -/
theorem branch_last (vs : List VarState) (v w : VarState) :
    (vs ++ [v]).zipWith (fun a b => {joinMay a b with uninit := joinUninit a.uninit b.uninit})
        (vs ++ [w]) = vs ++ [{joinMay v w with uninit := joinUninit v.uninit w.uninit}] := by
  apply join_last
  intro a
  simp [Untouched.joinMay_self, Untouched.joinUninit_of_subset _ _ (fun _ h => h)]

/-- A loop retains the pending paths at entry. -/
theorem loop_last (vs : List VarState) (v w : VarState) :
    (vs ++ [v]).zipWith joinMay (vs ++ [w]) = vs ++ [joinMay v w] :=
  join_last _ Untouched.joinMay_self vs v w

/-- The state comparison tests all the variable records. -/
theorem vars_beq {a b : State} (same : (a == b) = true) : (a.vars == b.vars) = true := by
  exact (Bool.and_eq_true_iff.mp same).1

/-- A stable head preserves the receiver record at the end of the list. -/
theorem loop_stable {vs : List VarState} {v w : VarState}
    (same : (((vs ++ [v]).zipWith joinMay (vs ++ [w])) == (vs ++ [v])) = true) :
    joinMay v w = v := by
  rw [loop_last] at same
  induction vs with
  | cons a vs ih =>
    simp only [List.cons_append, List.cons_beq_cons, Bool.and_eq_true] at same
    exact ih same.2
  | nil =>
    have eq : (joinMay v w == v) = true := by simpa using same
    have parts := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp eq).2).2).2).2
    simp only [Bool.and_eq_true] at parts
    obtain ⟨moved, held, touched, pieces⟩ := parts
    unfold joinMay
    rw [show union v.moved w.moved = v.moved from eq_of_beq moved,
      show joinUninit v.held w.held = v.held from eq_of_beq held,
      show union v.touched w.touched = v.touched from eq_of_beq touched,
      show union v.pieces w.pieces = v.pieces from eq_of_beq pieces]

/-- Filling a part can remove or split a pending marker. It creates
no marker outside the previous pending paths. -/
theorem initPart_covered {parts : List Path} {t : Ty} {q p : Path}
    (mem : p ∈ initPart prog parts t q) : ∃ u ∈ parts, u <+: p := by
  unfold initPart at mem
  dsimp only at mem
  split at mem
  · exact ⟨p, (List.mem_filter.mp mem).1, List.prefix_refl _⟩
  · rename_i u found
    rcases List.mem_append.mp mem with kept | added
    · exact ⟨p, (List.mem_filter.mp (List.mem_of_mem_erase kept)).1, List.prefix_refl _⟩
    obtain ⟨tail, _, rfl⟩ := List.mem_map.mp added
    exact ⟨u, (List.mem_filter.mp (List.mem_of_find?_eq_some found)).1, List.prefix_append _ _⟩

/-- A block has no loop exits of its own. It may still return. -/
def QuietBlock (b : List Stmt) : Prop :=
  exitOutside b = none ∧ blockOwnExits b = false

theorem QuietBlock.nil : QuietBlock [] := ⟨rfl, rfl⟩

theorem QuietBlock.ret (value : Option Expr) (rest : QuietBlock body) : QuietBlock (.ret value :: body) :=
  ⟨rfl, by simp [blockOwnExits, Stmt.ownExits, rest.2]⟩

open Untouched

/-- Validating a block that control cannot reach never makes its end reachable. -/
def StaysDead (prog : Program) (fd : FunDecl) (body : List Stmt) : Prop :=
  ∀ ⦃s last : State⦄, s.live = false → (checkBlock prog fd body).run s = .ok ((), last) → last.live = false

variable {tail : List Stmt}

theorem StaysDead.nil : StaysDead prog fd [] := by
  intro s last dead ok
  rw [checkBlock_nil] at ok
  cases ok
  exact dead

theorem StaysDead.scoped (inner : StaysDead prog fd body) (dead : s.live = false)
    (ok : (checkScope prog fd body).run s = .ok ((), last)) : last.live = false := by
  obtain ⟨_, ran, same, _⟩ := checkScope_block ok
  exact same.trans (inner dead ran)

end MojoGrimoire.Check
