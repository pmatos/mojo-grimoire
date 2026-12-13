import MojoGrimoire.Check.KeepSteps

/-!
Checking a plain expression keeps every variable record, whatever the
state and the program: as a value or by reference, as an argument, as an
index and as the operand whose type a comparison reads. So does checking
the indices of a plain place, and plain arguments.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on these facts once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

theorem checkIndices_vars (prog : Program) {p : Place}
    (indexed : ∀ typed, SameVars (indicesOf prog typed p)) : SameVars (checkIndices prog p) := by
  rw [checkIndices_eq]
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply checkIndices_vars)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply finishCall_vars)

/-- What checking a place keeps. -/
structure PlaceKept (prog : Program) (p : Place) : Prop where
  typed : SameVars (typePlace prog p)
  indexed : ∀ typed, SameVars (indicesOf prog typed p)

/-- What checking an expression keeps, in each of its uses. -/
structure ExprKept (prog : Program) (e : Expr) : Prop where
  checked : ∀ asRef late target arg, SameVars (checkExprAs prog asRef e late target arg)
  passed : ∀ fit callee prm load, SameVars (checkArg prog fit callee prm load e)
  typed : SameVars (typeArg prog e)
  index : ∀ base, SameVars (checkIndex prog base e)
  indexed : ∀ p, e = .place p → ∀ typed, SameVars (indicesOf prog typed p)

/-- What checking arguments keeps. -/
structure ArgsKept (prog : Program) (es : List Expr) : Prop where
  typed : SameVars (typeArgs prog es)
  checked : ∀ fit callee load ps n m, SameVars (checkArgs prog fit callee load ps es n m)
  printed : SameVars (printArgs prog es)
  each : ∀ e ∈ es, ExprKept prog e

/-- A plain operand that is no place keeps the variables in every use
once its check and its typing do. -/
theorem operandKept {prog : Program} {e : Expr} (plain : plainExpr e = true) (notPlace : ∀ p, e ≠ .place p)
    (checked : ∀ asRef late target arg, SameVars (checkExprAs prog asRef e late target arg))
    (typed : SameVars (typeArg prog e)) : ExprKept prog e :=
  have passed : ∀ fit callee prm load, SameVars (checkArg prog fit callee prm load e) :=
    fun fit callee prm load => by
      rw [checkArg_operand prog fit callee prm load notPlace
        (fun t es eq => by rw [eq] at plain; simp [plainExpr] at plain) (plainExpr_noTransfer plain)]
      exact passExprArg_vars prog fit callee prm e (fun r => checked r _ _ _) (Preserves.pure _)
  ⟨checked, passed, typed, fun base => checkIndex_vars prog base e checked passed,
    fun p eq => absurd eq (notPlace p)⟩

mutual
theorem placeKept (prog : Program) : (p : Place) → plainPlace p = true → PlaceKept prog p
  | .var x, _ => ⟨by rw [typePlace_var]; keep_steps, fun _ => by rw [indicesOf_atVar]; exact Preserves.pure _⟩
  | .field p f, h => by
    simp only [plainPlace] at h
    obtain ⟨pt, pi⟩ := placeKept prog p h
    have lacked : SameVars (rejectLackedMember prog p f) := fun s out a ok => by
      rw [rejectLackedMember_readOnly prog p f s out a ok]
    exact ⟨by rw [typePlace_field]; exact Preserves.bind lacked fun _ => by keep_steps,
      fun typed => by rw [indicesOf_atField]; exact pi typed⟩
  | .index p i, h => by
    simp only [plainPlace, Bool.and_eq_true] at h
    obtain ⟨pt, pi⟩ := placeKept prog p h.1
    obtain ⟨_, _, _, ii, _⟩ := exprKept prog i h.2
    exact ⟨by rw [typePlace_index]; keep_steps, fun _ => by rw [indicesOf_index]; keep_steps⟩
  | .transferred _, h => by simp [plainPlace] at h

theorem exprKept (prog : Program) : (e : Expr) → plainExpr e = true → ExprKept prog e
  | .int n, h => by
    have checked : ∀ asRef late target arg, SameVars (checkExprAs prog asRef (.int n) late target arg) :=
      fun _ _ _ _ => by rw [checkExprAs_int]; exact Preserves.pure _
    exact operandKept h (fun _ => nofun) checked (by rw [typeArg.eq_def]; keep_steps)
  | .bool b, h => by
    have checked : ∀ asRef late target arg, SameVars (checkExprAs prog asRef (.bool b) late target arg) :=
      fun _ _ _ _ => by rw [checkExprAs_bool]; exact Preserves.pure _
    exact operandKept h (fun _ => nofun) checked (by rw [typeArg.eq_def]; keep_steps)
  | .place p, h => by
    simp only [plainExpr] at h
    obtain ⟨pt, pi⟩ := placeKept prog p h
    have checked : ∀ asRef late target arg, SameVars (checkExprAs prog asRef (.place p) late target arg) :=
      fun _ _ _ _ => by rw [checkExprAs_place]; keep_steps
    have passed : ∀ fit callee prm load, SameVars (checkArg prog fit callee prm load (.place p)) :=
      fun _ _ _ _ => by rw [checkArg_place]; keep_steps
    exact ⟨checked, passed, by rw [typeArg.eq_def]; keep_steps,
      fun base => checkIndex_vars prog base _ checked passed, fun q eq => by cases eq; exact pi⟩
  | .unary op a, h => by
    simp only [plainExpr] at h
    obtain ⟨ac, _, at_, _, _⟩ := exprKept prog a h
    have checked : ∀ asRef late target arg, SameVars (checkExprAs prog asRef (.unary op a) late target arg) :=
      fun _ _ _ _ => by rw [checkExprAs_unary_modes, checkExprAs.eq_def]; keep_steps
    exact operandKept (by simpa [plainExpr] using h) (fun _ => nofun) checked
      (by rw [typeArg.eq_def]; keep_steps)
  | .binary op a b, h => by
    have plain := h
    simp only [plainExpr, Bool.and_eq_true] at h
    obtain ⟨ac, _, at_, _, _⟩ := exprKept prog a h.1
    obtain ⟨bc, bp, bt, _, _⟩ := exprKept prog b h.2
    have clean : gettersHaveCleanup prog [a, b] = false :=
      plainArgs_clean prog [a, b] (by simp [plainArgs, h.1, h.2])
    have checked : ∀ asRef late target arg, SameVars (checkExprAs prog asRef (.binary op a b) late target arg) :=
      fun _ _ _ _ => by
        rw [checkExprAs_binary_modes, checkExprAs.eq_def]
        dsimp only
        exact checkBinaryTemps_vars prog op clean (plainExpr_drops b h.2) fun delayed right cells =>
          checkBinary_vars prog op a b at_ bt
            (by split <;> first | exact Preserves.pure _ | simp_all [plainExpr])
            (fun r => ac r _ _ _) (fun r => bc r _ _ _)
            (fun fit prm => (bp _ _ _ _).bind fun _ => Preserves.pure _) cells
    exact operandKept plain (fun _ => nofun) checked (by rw [typeArg.eq_def]; keep_steps)
  | .call f args, h => by
    have plain := h
    simp only [plainExpr] at h
    obtain ⟨_, _, _, each⟩ := argsKept prog args h
    have clean := plainArgs_clean prog args h
    have checked : ∀ asRef late target arg, SameVars (checkExprAs prog asRef (.call f args) late target arg) :=
      fun _ _ _ _ => by
        rw [checkExprAs_call]
        simp only [lenCall_eq]
        keep_steps
        all_goals first
          | (rw [finishGetterLoads_clean prog _ _ clean]; exact Preserves.pure _)
          | (rw [forM_checkPrintLiteralDrops_plain prog h]; exact Preserves.pure _)
          | exact (each _ (by simp_all)).indexed _ rfl _
          | exact (each _ (by simp_all)).checked _ _ _ _
          | (rw [checkPrintLiteralDrops_other prog fun _ _ _ _ _ =>
              plainExpr_noDrops ((plainArgs_iff _).mp h _ (by assumption)) _ _ _ _]
             exact Preserves.pure _)
          | (simp [plainArgs, plainExpr] at h; done)
          | (simp_all [plainArgs, plainExpr]; done)
          | cases ‹Expr.place _ :: _ = [Expr.list _ _]›
    exact operandKept plain (fun _ => nofun) checked (by rw [typeArg.eq_def]; keep_steps)
  | .str _, h | .transfer _, h | .copy _, h | .method .., h | .list .., h | .listInit .., h
  | .withDrops .., h | .temp .., h => by simp [plainExpr] at h

theorem argsKept (prog : Program) : (es : List Expr) → plainArgs es = true → ArgsKept prog es
  | [], _ => by
    refine ⟨by rw [typeArgs.eq_1]; exact Preserves.pure _, fun _ _ _ ps _ _ => ?_,
      by rw [printArgs_nil]; exact Preserves.pure _, fun _ => nofun⟩
    cases ps <;> (rw [checkArgs.eq_def]; keep_steps)
  | e :: es, h => by
    simp only [plainArgs, Bool.and_eq_true] at h
    have ek := exprKept prog e h.1
    obtain ⟨ec, ep, et, _, _⟩ := exprKept prog e h.1
    obtain ⟨st, sc, sp, se⟩ := argsKept prog es h.2
    refine ⟨by rw [typeArgs.eq_2]; keep_steps, fun _ _ load ps _ _ => ?_, ?_, ?_⟩
    · cases ps <;> (rw [checkArgs.eq_def]; simp only [plainExpr_argChecked load h.1]; keep_steps)
      all_goals exact Preserves.agrees (ep _ _ _ _) (checkArg_agrees _ _ _ _ _ _ _)
    · rw [printArgs_cons, printArg_value prog (fun _ eq => by rw [eq] at h; simp [plainExpr] at h)
        (fun _ _ _ _ _ => plainExpr_noDrops h.1 _ _ _ _)]
      keep_steps
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ek
      · exact se x mem
end

end MojoGrimoire.Check.Untouched
