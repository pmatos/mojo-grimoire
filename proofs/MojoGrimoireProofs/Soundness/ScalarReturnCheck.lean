import MojoGrimoireProofs.Soundness.ScalarSimple
import MojoGrimoireProofs.Soundness.ScalarScopeCheck
import MojoGrimoireProofs.Soundness.ScalarReturn
import MojoGrimoireProofs.Check.StmtCases

/-!
Checking a `return` in a scalar body. Its value has the body's result
type, and a bare `return` is allowed only in a body whose result type is
`None`. Returning a variable copies its value, and returning a reference
the value it points at; neither moves anything. Nothing after the
`return` is reachable.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck ScalarCheck

/-- The check of the state at a `return` only reads it. -/
theorem exitReads (prog : Program) (s : Check.State) :
    CheckReads (checkExit prog) s (fun _ => True) := by
  unfold checkExit flowCheck flowCheckAt
  apply CheckReads.bindGet
  intro c
  split
  · apply CheckReads.bindGet
    intro c'
    apply CheckReads.bindGet
    intro c''
    apply CheckReads.bind (CheckReads.forIn_unit _ _ fun v _ => ?_)
    · intro _ _
      apply CheckReads.bind (CheckReads.forIn_unit _ _ fun v _ => ?_) fun _ _ => CheckReads.pure _ trivial
      repeat' split
      all_goals first
        | exact CheckReads.fail _
        | exact CheckReads.pure (post := fun _ => True) _ trivial
        | exact CheckReads.bind (endReads prog _ v) fun _ _ => CheckReads.pure (post := fun _ => True) _ trivial
    · dsimp only
      split
      · exact CheckReads.fail _
      · split
        · exact CheckReads.fail _
        · exact CheckReads.pure (post := fun _ => True) _ trivial
  · exact CheckReads.pure _ trivial

/-- The value of a `return` is checked as any other expression of the
fragment. A variable is copied, which changes nothing: it holds no pointer. -/
theorem returnValueReads {prog : Program} {s : Check.State} {e : Expr} {Q : Ty → Prop}
    (whole : Check.RefFacts.VarOrigins s.vars) (check : CheckReads (checkExpr prog e) s Q) :
    CheckReads (checkReturnValue prog e) s Q := by
  by_cases var : ∃ x, e = .place (.var x)
  · obtain ⟨x, rfl⟩ := var
    have plain : PlainPlace prog s (.var x) := plainFields (x := x) (steps := []) rfl fun v found =>
      ⟨v.ty, rfl, whole.plain v (List.mem_of_find?_eq_some found)⟩
    have read := copiedKnown (next := pure) (.inr plain) ((bind_pure (checkExpr prog (.place (.var x)))).symm ▸ check)
    simpa only [checkReturnValue, Check.checkIndices_var, pure_bind, bind_pure] using read
  · rw [Check.checkReturnValue_other prog fun x eq => var ⟨x, eq⟩]
    exact check

/-- Checking the value of `return e` for a scalar `e` derives it at the
result type and only records changes. -/
theorem checkedReturnValue {L R : List Name} {P : List (Name × Ty)} {prog : Program} {s : Check.State} {e : Expr} (target : Ty)
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars)
    (h : opExpr prog P e = true) (avoid : opListUses prog L R e = true) :
    CheckReads (checkInitValue prog target e (checkReturnValue prog e)) s
      (fun _ => ScalarTypedAs prog (Strict s) s.vars e target) := by
  exact checkedInitValueOf target h (returnValueReads (s := booked s _) locals.access.varOrigins
    (checkedScalarExpr (s := booked s _) ⟨mode.phase, mode.quiet⟩ fragment locals.noTemps locals.access h avoid false))

/-- A checked `return` in a body with no origin and scalar parameters gives
back a value of the body's result type, and nothing after it is reachable. -/
theorem checkedRetStmt {L R : List Name} {P : List (Name × Ty)} {prog : Program} {sig : FunDecl} {s s' : Check.State} {value : Option Expr}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars)
    (origin : sig.origin = none) (params : ∀ prm ∈ sig.params, ArgParam prog prm) (result : ValueTy sig.result)
    (exprs : ∀ e, value = some e → opExpr prog P e = true)
    (avoid : ∀ e, value = some e → opListUses prog L R e = true)
    (check : (checkSimple prog sig (.ret value)).run s = .ok ((), s')) :
    CheckedScalarStmt prog L R P sig.result (.ret value) s s' := by
  unfold checkSimple at check
  dsimp only at check
  have finish {mid : Check.State} (none : mid.tries = []) (h : (leaveReturn prog).run mid = .ok ((), s')) :
      s' = {mid with live := false, changes := s'.changes} := by
    unfold leaveReturn at h
    have get : (MonadState.get : CheckM State).run mid = .ok (mid, mid) := rfl
    rw [bindOk _ get] at h
    simp only [none, returnEdge] at h
    obtain ⟨⟨⟩, mid', exit, last⟩ := bind_ok h
    obtain ⟨eq, -⟩ := exitReads prog mid mid.changes () mid' exit
    cases last
    rw [eq]
  have tries : s.tries = [] := (errorEdges_quiet mode.quiet).2.1
  cases value with
  | none =>
    cases none : sig.result == .noneType with
    | false =>
      simp only [none, Bool.false_eq_true, ite_false] at check
      obtain ⟨_, _, h, _⟩ := bind_ok check
      exact nomatch h
    | true =>
      simp only [none, ite_true, origin, Option.isSome_none, Bool.false_eq_true, ite_false] at check
      rw [finish tries check]
      exact ⟨fun _ => RunsStmt.ret (fun _ h => nomatch h) result (fun _ => eq_of_beq none),
        (fun h => nomatch h), locals, by simp [falls], rfl, rfl⟩
  | some e =>
    have allNoOut : ∀ p ∈ sig.params, p.conv ≠ .out := by
      intro p mem
      rcases (params p mem).1 with h | h | h <;> simp [h]
    have resNone : sig.resultOut = none := Check.resultOut_none allNoOut
    have noOut : sig.params.head?.any (·.conv == .out) = false := by
      cases hp : sig.params with
      | nil => rfl
      | cons prm rest =>
        rcases (params prm (by simp [hp])).1 with h | h | h <;> simp [h]
    simp only [origin, resNone, noOut, Bool.and_false, Bool.false_eq_true, ite_false] at check
    obtain ⟨⟨⟩, mid, first, rest⟩ := bind_ok check
    obtain ⟨same, typed⟩ :=
      checkedReturnValue sig.result mode fragment locals (exprs e rfl) (avoid e rfl) s.changes () mid first
    rw [finish (by rw [same]; exact tries) rest, same]
    exact ⟨fun strict => RunsStmt.ret (fun e' h => by cases h; exact typed.strict strict) result
        (fun h => nomatch h), (fun h => nomatch h), locals, by simp [falls], rfl, rfl⟩

end MojoGrimoire.Soundness
