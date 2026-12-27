import MojoGrimoireProofs.Soundness.Ended.Sequences

/-!
A list literal in both runs: its elements are evaluated in turn, then read in
turn, and the list holds what they gave.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Interp MojoGrimoire.Check MojoGrimoire.Elab

variable {t T : Thunk (List Name)} {s S s' S' : St} {v : Value} {h h' h'' : Held} {env : Env} {q : Program} [NoCopies q]

omit [NoCopies q] in
/-- An operand that the check accepts is no literal, so that a literal around it that stands changes nothing. -/
theorem operand_standing {e : Expr} {l : Option Late} {s S : St} (acc : operand q h e = some (h', l)) (sc : Scope s.store S.store h env) (st : Bool) :
    (∀ n, evalOperand q n env e st = evalOperand q n env e) ∧
    ∀ n, evalOperand (stripProgram q) n env (stripExpr e) st = evalOperand (stripProgram q) n env (stripExpr e) := by
  have both {prog : Program} {e : Expr} (step : ∀ n, evalOperand prog (n + 1) env e st = evalOperand prog (n + 1) env e) (n : Nat) :
      evalOperand prog n env e st = evalOperand prog n env e := by
    cases n with
    | zero => simp only [evalOperand]
    | succ n => exact step n
  cases operand_cases acc with
  | place =>
    rw [stripExpr]
    exact ⟨both fun n => by simp only [evalOperand_place], both fun n => by simp only [evalOperand_place]⟩
  | last =>
    rw [ends_strip, ends_strip, stripExpr]
    refine ⟨both fun n => ?_, both fun n => by simp only [evalOperand_place]⟩
    simp only [evalOperand, lateElem, Expr.asTransfer, Expr.takenReceiver?, Interp.lateCall]
  | ends acc' _ =>
    obtain ⟨x, g₁, _, is, -, -, -, -, same⟩ := place_ends acc'
    rw [ends_strip, stripExpr]
    exact ⟨both fun n => by simp only [evalOperand_ends is sc (same q env)], both fun n => by simp only [evalOperand_place]⟩
  | value acc' is plain strip way =>
    rw [strip]
    refine ⟨both fun n => ?_, both fun n => ?_⟩
    · rcases way with rfl | ⟨pre, early, post, rfl⟩
      · rw [(evalOperand_computed is n env _).1, (evalOperand_computed is n env _).1]
      · rw [(evalOperand_computed is n env _).2 pre early post (ends_explicit acc' q env),
          (evalOperand_computed is n env _).2 pre early post (ends_explicit acc' q env)]
    · rw [(evalOperand_computed (computed_strip is plain) n env _).1, (evalOperand_computed (computed_strip is plain) n env _).1]

omit [NoCopies q] in
/-- The elements of a literal are evaluated in turn. -/
theorem elementsStep {n : Nat} (O : OperandOk q n) (st st' : Bool) (args : List Expr) : ∀ {h h' : Held} {ls : List (Option Late)} (made Made : List (Operand × Expr))
    (_ : written q h args = some (h', ls)) {s S : St} (_ : Good s S) (_ : Scope s.store S.store h env),
    Sim t T (operandsReleasing.go env (evalOperand q n env · st) args made)
      (fun N => operandsReleasing.go env (evalOperand (stripProgram q) N env · st') (stripExprs args) Made) s S
      fun os Os s' S' => ∃ xs Xs, os = made.reverse.map (·.1) ++ xs ∧ Os = Made.reverse.map (·.1) ++ Xs ∧ Opers Eq s'.store S'.store h' env ls xs Xs ∧
        Moves h h' env s.store S.store s'.store S'.store := by
  induction args with
  | nil =>
    intro h h' ls made Made k s S g sc
    rw [written] at k; cases k
    rw [stripExprs]
    simp only [operandsReleasing.go]
    exact .pure g ⟨[], [], by simp, by simp, .nil, .refl sc⟩
  | cons a args ih =>
    intro h h' ls made Made k s S g sc
    rw [written] at k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨⟨h₁, l⟩, k₁, ⟨h₂, ls'⟩, k₂, e⟩ := k
    cases e
    rw [stripExprs]
    simp only [operandsReleasing.go, (operand_standing k₁ sc st).1, (operand_standing k₁ sc st').2]
    refine (Sim.releasing (O k₁ g sc)).bind fun o o' s' S' g ⟨p, m⟩ => ?_
    refine (ih ((o, a) :: made) ((o', stripExpr a) :: Made) k₂ g m.scope).weaken fun os Os s' S' g ⟨xs, Xs, e, e', ps, m'⟩ => ?_
    exact ⟨o :: xs, o' :: Xs, by simp [e], by simp [e'], .cons rfl rfl (p.move m') ps, m.trans m'⟩

theorem packed_each {prog : Program} [NoCopies prog] (n : Nat) (ev : Evaluators) (t : Option Ty) {vs ws : List Value} (e : Each Eq vs ws) :
    (vs.mapM fun v => moved prog n ev t v.narrow) = Pure.pure (ws.map Value.narrow) := by
  have : vs = ws := by
    induction e with
    | nil => rfl
    | cons e _ ih => rw [e, ih]
  subst this
  exact mapM_pure fun v _ => moved_still prog n ev t v.narrow

theorem literalStep {n : Nat} (O : OperandOk q n) : LiteralOk q n := by
  intro env h h' h'' es ls s S t T u u' st st' k k' g sc
  unfold literalOf operandsReleasing
  refine (elementsStep O st st' es [] [] k g sc).bind fun os Os s' S' g ⟨xs, Xs, e, e', ps, m⟩ => ?_
  simp only [List.reverse_nil, List.map_nil, List.nil_append] at e e'
  subst e e'
  have ranks := ps.ranks (rank := Operand.literalRank) fun x o e r => by subst e; cases x <;> simp_all [Operand.rank, Operand.literalRank]
  unfold Interp.literalOf movedElement literalValue literalValues
  simp only [loadFirst_two ranks.1, loadFirst_two ranks.2]
  refine (loadsStep (P := Eq) (P' := Eq) (fun a A g sc p k => ?_) ps g m.scope k').bind
    fun vs Vs s'' S'' g₂ ⟨⟨ws, _, flat, e, E⟩, e', f⟩ => ?_
  · subst a A
    simp only [moved_still, ite_self, bind_pure]
    cases n with
    | zero => exact Sim.fuel
    | succ n =>
      refine Sim.succ ?_
      simp only [evaluators]
      refine (simLoad g sc p k n).weaken fun v w s' S' g ⟨e, f, e', fewer⟩ => ?_
      subst e
      exact ⟨⟨v, f, rfl, rfl⟩, e', fewer⟩
  · subst e'
    rw [packed_each n _ _ e]
    simp only [fun N => packed_each (prog := stripProgram q) N (evaluators (stripProgram q) N env) (u'.map seqElem) E, pure_bind]
    refine .pure g₂ ⟨rfl, ?_, m.trans f.moves⟩
    rw [Value.packed, Flat.list]
    refine ⟨Storage.Counted.ofList _, fun v hv => ?_⟩
    rw [Storage.toList_ofList, List.map_map] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact (flat w hw).narrow.narrow

end MojoGrimoire.Soundness.Ended
