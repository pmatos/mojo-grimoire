import MojoGrimoireProofs.Check.InitializerEntry
import MojoGrimoireProofs.Check.PartLists
import MojoGrimoireProofs.Check.ElaborationTypeRead

/-!
The joins used when validating an initializer. The scope rule isolates
the block before local cleanup. A join changes only the last record, the
one of the receiver.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core CallInput TypeCleanup

variable {prog : Program} {fd : FunDecl} {s last : State} {c : Expr} {yes no body : List Stmt}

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

/-- Two live branches that an error can reach combine pending paths, while a
loop head retains the pending paths from before the loop. -/
theorem joinStates_live {a b : State} (left : a.live = true) (right : b.live = true)
    (reachedLeft : a.phantom = false) (reachedRight : b.phantom = false) :
    joinStates a b = {a with
      vars := a.vars.zipWith (fun v w => {joinMay v w with uninit := joinUninit v.uninit w.uninit}) b.vars
      stale := union a.stale b.stale} := by
  simp [joinStates, left, right, reachedLeft, reachedRight]

/-- Only an arm that can reach the join contributes its pending paths, where an error can reach the
arms. -/
theorem joinStates_deadLeft {a b : State} (dead : a.live = false) (reached : a.phantom = false) :
    joinStates a b = b := by
  simp [joinStates, dead, reached]

theorem joinStates_deadRight {a b : State} (alive : a.live = true) (dead : b.live = false)
    (reached : a.phantom = false) : joinStates a b = a := by
  simp [joinStates, alive, dead, reached]

/-- Adding uninitialized paths that the list already covers changes nothing. -/
theorem joinUninit_of_subset (parts remaining : List Path) (subset : remaining ⊆ parts) :
    joinUninit parts remaining = parts := by
  induction remaining with
  | nil => rfl
  | cons p rest ih =>
    have covered : parts.any (·.isPrefixOf p) = true := List.any_eq_true.mpr
      ⟨p, subset (.head _), List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)⟩
    have same : uninitialize parts p = parts := by simp [uninitialize, covered]
    change joinUninit (uninitialize parts p) rest = parts
    rw [same]
    exact ih (fun _ mem => subset (.tail _ mem))

/-- Joining a record with itself gives the record. -/
theorem joinMay_self (v : VarState) : joinMay v v = v := by
  cases v
  simp [joinMay, union, joinUninit_of_subset _ _ (fun _ h => h)]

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
  simp [joinMay_self, joinUninit_of_subset _ _ (fun _ h => h)]

/-- A loop retains the pending paths at entry. -/
theorem loop_last (vs : List VarState) (v w : VarState) :
    (vs ++ [v]).zipWith joinMay (vs ++ [w]) = vs ++ [joinMay v w] :=
  join_last _ joinMay_self vs v w

/-- A stable head preserves the receiver record at the end of the list. -/
theorem loop_stable {vs : List VarState} {v w : VarState}
    (same : (vs ++ [v]).zipWith joinMay (vs ++ [w]) = vs ++ [v]) : joinMay v w = v := by
  rw [loop_last] at same
  exact List.head_eq_of_cons_eq (List.append_cancel_left same)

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

theorem QuietBlock.assign {p : Place} {e : Expr} (rest : QuietBlock body) :
    QuietBlock (.assign p e :: body) :=
  ⟨(exitOutside_assignment _ _ _).trans rest.1, by simp [blockOwnExits, Stmt.ownExits, rest.2]⟩

theorem QuietBlock.branch (left : QuietBlock yes) (right : QuietBlock no) (rest : QuietBlock body) :
    QuietBlock (.ifElse c yes no :: body) := by
  refine ⟨?_, by simp [blockOwnExits, Stmt.ownExits, left.2, right.2, rest.2]⟩
  have arm (b : Bool) (block : List Stmt) (quiet : QuietBlock block) : ∃ ends,
      (if b then blockExitFrom block false else (none, true)) = (none, ends) := by
    cases b
    · exact ⟨true, rfl⟩
    · exact ⟨_, Prod.ext quiet.1 rfl⟩
  obtain ⟨endsYes, left⟩ := arm (canTake c true) yes left
  obtain ⟨endsNo, right⟩ := arm (canTake c false) no right
  rw [exitOutside, blockExitOutside_cons, stmtExitOutside, stmtExitFrom, left]
  dsimp only
  rw [right]
  cases endsYes <;> cases endsNo <;> first | exact rest.1 | rfl

theorem QuietBlock.loop {tail : List Stmt} (rest : QuietBlock tail) :
    QuietBlock (.whileLoop c body :: tail) := by
  refine ⟨?_, by simp [blockOwnExits, Stmt.ownExits, rest.2]⟩
  rw [exitOutside, blockExitOutside_cons, stmtExitOutside, stmtExitFrom]
  cases !canTake c false && (blockExitFrom body true).1.isNone
  · exact rest.1
  · rfl

end MojoGrimoire.Check
