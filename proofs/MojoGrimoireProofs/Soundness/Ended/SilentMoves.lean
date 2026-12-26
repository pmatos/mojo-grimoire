import MojoGrimoireProofs.Soundness.Ended.Places

/-!
No program that the check accepts holds a move that is not made (`Expr.silent?`): what it follows is
evaluated as it is written, with the ends around it.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {q : Program} {h h' : Held}

/-- A place that the check follows does not move at its own ends. -/
theorem expr_unsame {p r : Place} (acc : expr q h (.withDrops (.place p) [r] [] []) = some h') : p.samePath r = false := by
  have still (no : (Expr.withDrops (.place p) [r] [] []).moved? = none) : p.samePath r = false := by
    simpa [Expr.moved?] using no
  cases p with
  | var x => exact still (expr_ends acc).1
  | index p i => exact still (elem_moved ..)
  | _ => simp [expr] at acc

theorem operand_unsame {p r : Place} {l : Option Late} (acc : operand q h (.withDrops (.place p) [r] [] []) = some (h', l)) :
    p.samePath r = false := by
  have from_expr {α : Type} {k : Held → Option α} {w : α}
      (acc : (expr q h (.withDrops (.place p) [r] [] [])).bind k = some w) : p.samePath r = false := by
    obtain ⟨_, acc, -⟩ := Option.bind_eq_some_iff.mp acc
    exact expr_unsame acc
  unfold operand at acc
  split at acc <;> first
    | (rename_i e; simp at e; done)
    | (rename_i e; cases e; exact from_expr acc)
    | (rw [Option.map_eq_bind] at acc; exact from_expr acc)

theorem arguments_unsame {ps : List Param} {p r : Place} {w : Held × List (Bool × Option Late) × List Name}
    (acc : arguments q h ps [.withDrops (.place p) [r] [] []] = some w) : p.samePath r = false := by
  rw [arguments.eq_def] at acc
  dsimp only at acc
  split at acc
  · cases acc
  split at acc
  · cases acc
  split at acc
  · split at acc
    · cases acc
    · simp [lend, made] at acc
  · obtain ⟨⟨_, _⟩, acc, -⟩ := Option.bind_eq_some_iff.mp acc
    exact operand_unsame acc

/-- So the only argument of a call is no place that moves where it dies (`Expr.silent?`). -/
theorem call_unsame {f : Name} {p r : Place} {pre post : List Place}
    (acc : call q h f [.withDrops (.place p) [r] [] []] pre post = some h') : p.samePath r = false := by
  have listed {w : Held × List (Option Late)} (acc : written q h [.withDrops (.place p) [r] [] []] = some w) : p.samePath r = false := by
    rw [written] at acc
    obtain ⟨⟨_, _⟩, acc, -⟩ := Option.bind_eq_some_iff.mp acc
    exact operand_unsame acc
  rw [call] at acc
  split at acc
  · cases acc
  split at acc
  · split at acc
    · simp [lenOf] at acc
    split at acc
    · cases acc
    obtain ⟨_, acc, -⟩ := Option.bind_eq_some_iff.mp acc
    exact listed acc
  · obtain ⟨_, acc, -⟩ := Option.bind_eq_some_iff.mp acc
    exact arguments_unsame acc

/-- A place with two layers of ends is evaluated as it is written. -/
theorem twice_explicit {p : Place} {a b c pre early post : List Place} (acc : expr q h (.withDrops (.place p) a b c) = some h')
    (prog : Program) (env : Env) : explicitBuiltinCopy prog env (.withDrops (.withDrops (.place p) a b c) pre early post) =
      .withDrops (.withDrops (.place p) a b c) pre early post := by
  simp only [explicitBuiltinCopy]
  unfold Expr.asTransfer
  split
  · rename_i e; simp at e
  · rename_i e
    simp only [Expr.withDrops.injEq, Expr.place.injEq] at e
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := e
    simp only [expr_unsame acc, Bool.false_and, Bool.false_eq_true, ite_false]
  · rename_i e; simp at e
  · rename_i e
    simp only [Expr.withDrops.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    simp [Expr.takenReceiver?]
  · rfl

/-- A call with ends around it is no value that stays where it is when its only argument does not move. -/
theorem call_ends_same {f : Name} {args : List Expr} {pre early post : List Place}
    (only : ∀ p r, args = [.withDrops (.place p) [r] [] []] → p.samePath r = false) :
    (Expr.withDrops (.call f args) pre early post).asTransfer = .withDrops (.call f args) pre early post := by
  unfold Expr.asTransfer
  split
  · rename_i e; simp at e
  · rename_i e; simp at e
  · rename_i e
    simp only [Expr.withDrops.injEq, Expr.call.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
    simp only [only _ _ rfl, Bool.false_and, Bool.false_eq_true, ite_false]
  · rename_i e
    simp only [Expr.withDrops.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    simp [Expr.takenReceiver?]
  · rfl

/-- So is a new struct, whose only argument is a field or an argument of its initializer. -/
theorem construct_unsame {c : Name} {p r : Place} {pre post : List Place}
    (acc : construct q h c [.withDrops (.place p) [r] [] []] pre post = some h') : p.samePath r = false := by
  rw [construct] at acc
  split at acc
  · cases acc
  obtain ⟨_, -, acc⟩ := Option.bind_eq_some_iff.mp acc
  split at acc
  · obtain ⟨_, acc, -⟩ := Option.bind_eq_some_iff.mp acc
    rw [fields.eq_def] at acc
    dsimp only at acc
    split at acc
    · cases acc
    split at acc
    · simp [made] at acc
    · obtain ⟨⟨_, _⟩, acc, -⟩ := Option.bind_eq_some_iff.mp acc
      exact operand_unsame acc
  · split at acc
    · cases acc
    obtain ⟨_, acc, -⟩ := Option.bind_eq_some_iff.mp acc
    exact arguments_unsame acc

theorem made_same {c : Name} {e : Expr} (acc : made q h c e = some h') : e.asTransfer = e := by
  rw [made.eq_def] at acc
  split at acc
  · rfl
  · split at acc
    · exact call_ends_same fun _ _ e => by subst e; exact construct_unsame acc
    · cases acc
  · cases acc

end MojoGrimoire.Soundness.Ended
