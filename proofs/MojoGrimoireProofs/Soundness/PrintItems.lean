import MojoGrimoire.Interp.Written
import MojoGrimoireProofs.Soundness.Runs

/-!
How `print`, `String` and `write` evaluate and read their arguments, where none of them raises: each is
evaluated in turn, and then each is read in turn. What an error would leave to die plays no part.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The operands of `es`, evaluated in turn after those made so far, `made`, the last first. -/
theorem operandsReleasing_go {env : Env} {operand : Expr → EvalM Operand} (es : List Expr) : ∀ made : List (Operand × Expr),
    Unraised ((fun os => made.reverse.map (·.1) ++ os) <$> es.mapM operand) (operandsReleasing.go env operand es made) := by
  induction es with
  | nil =>
    intro made
    simp only [operandsReleasing.go, List.mapM_nil, map_pure, List.append_nil]
    exact .refl _
  | cons e es ih =>
    intro made
    have same : (fun os => made.reverse.map (·.1) ++ os) <$> (e :: es).mapM operand =
        (do let o ← operand e; (fun os => ((o, e) :: made).reverse.map (·.1) ++ os) <$> es.mapM operand) := by
      rw [List.mapM_cons]
      simp only [map_bind, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append, bind_pure_comp, Functor.map_map]
    rw [same]
    unfold operandsReleasing.go
    exact (Unraised.releasing _ _).bind fun o => ih _

/-- Where no expression raises, their operands are evaluated in turn. -/
theorem operandsReleasing_turns (env : Env) (operand : Expr → EvalM Operand) (es : List Expr) :
    Unraised (es.mapM operand) (operandsReleasing env operand es) := by
  have go := operandsReleasing_go (env := env) (operand := operand) es []
  unfold operandsReleasing
  simpa using go

/-- One argument of `print`, evaluated by `operand`: a string literal is
kept as it is, and any other expression is evaluated into an operand,
not read. -/
def printPart (operand : Expr → EvalM Operand) : Expr → EvalM (Sum String Operand)
  | .str t => pure (.inl t)
  | a => do pure (.inr (← operand a))

/-- An argument of `print` that is no string literal is evaluated into an
operand. -/
theorem printPart_operand (operand : Expr → EvalM Operand) {a : Expr} (notStr : ∀ t, a ≠ .str t) :
    printPart operand a = (do pure (.inr (← operand a))) := by
  cases a <;> first | exact absurd rfl (notStr _) | rfl

/-- An argument of `print` with what it gives (`printPart`). -/
def printItem (operand : Expr → EvalM Operand) (a : Expr) : EvalM (Expr × (String ⊕ Operand)) := do
  pure (a, ← printPart operand a)

/-- Without the arguments, what each gives. -/
theorem printItem_parts (operand : Expr → EvalM Operand) (args : List Expr) :
    (fun items => items.map (·.2)) <$> args.mapM (printItem operand) = args.mapM (printPart operand) := by
  induction args with
  | nil => simp
  | cons a args ih =>
    rw [List.mapM_cons, List.mapM_cons, ← ih]
    simp [printItem]

/-- The arguments with the texts that they are and the operands that they give, evaluated in turn. -/
theorem withTexts_turns (operand : Expr → EvalM Operand) (args : List Expr) :
    (do pure (withTexts args (← (args.filter fun a => !a matches .str _).mapM operand))) = args.mapM (printItem operand) := by
  induction args with
  | nil => simp [withTexts]
  | cons a args ih =>
    rw [List.mapM_cons, ← ih]
    by_cases text : ∃ t, a = .str t
    · obtain ⟨t, rfl⟩ := text
      simp [printItem, printPart, withTexts]
    · have no : ∀ t, a ≠ .str t := fun t e => text ⟨t, e⟩
      have kept : (a :: args).filter (fun a => !a matches .str _) = a :: args.filter fun a => !a matches .str _ := by
        cases a <;> first | rfl | exact absurd rfl (no _)
      have here : ∀ o os, withTexts (a :: args) (o :: os) = (a, .inr o) :: withTexts args os := by
        intro o os; cases a <;> first | rfl | exact absurd rfl (no _)
      rw [kept]
      simp [printItem, printPart_operand operand no, List.mapM_cons, here]

/-- How `print` reads what an argument gave. -/
def shownPart (load : Operand → EvalM Value) : String ⊕ Operand → EvalM Written
  | .inl t => pure (Sum.inl t)
  | .inr (.loc r) => do pure (.inr ((← shownList (← readRef r)).narrow, none))
  | .inr o => do
    let made ← load o
    let v := (← shownList made).narrow
    pure (.inr (v, if made matches .view .. then none else some (o matches .literal ..)))

/-- The rank of what `print` reads. -/
def partRank : String ⊕ Operand → Nat
  | .inr o => o.rank
  | .inl _ => 2

/-- Where no argument raises and none is read before the others, the arguments of `print` are evaluated in turn and
then read in turn. -/
theorem writtenArgs_turns (env : Env) (operand : Expr → EvalM Operand) (load : Operand → EvalM Value) (args : List Expr)
    (call : GetterCall) : ∃ early : List (Expr × (String ⊕ Operand)) → EvalM (List Written),
    Unraised (do
      let items ← args.mapM (printItem operand)
      if items.all (partRank ·.2 == 2) then items.mapM (shownPart load ·.2) else early items)
      (Interp.writtenArgs env operand load args call) := by
  apply Exists.intro
  · rw [← withTexts_turns]
    simp only [bind_assoc, pure_bind]
    unfold Interp.writtenArgs
    refine (operandsReleasing_turns env operand _).bind fun os => ?_
    generalize withTexts args os = items
    extract_lets given late read stage
    have ranked : late = (partRank ·.2) := by funext ⟨_, part⟩; cases part <;> rfl
    have reads : read = (shownPart load ·.2) := by funext ⟨_, part⟩; rcases part with _ | (_ | _) <;> rfl
    split
    · rename_i two
      have two : given.all (partRank ·.2 == 2) = true := two
      have ranks : ∀ item ∈ given, partRank item.2 = 2 := by simpa using two
      have none : given.any (late · == 1) = false := by
        rw [ranked, List.any_eq_false]; intro item mem; simp [ranks item mem]
      rw [none, reads]
      unfold loadFirst
      rw [ranked]
      simp only [two, Bool.false_eq_true, ite_true, ite_false]
      exact .refl _
    · exact .refl _

/-- A call that writes what `args` gave, none of which fills a hidden variable, ends what they gave first. -/
theorem endWritten_plain {args : List Expr} (fills : tempsList args = []) (call : GetterCall) (k : Nat) (vs : List Written)
    (drop : EvalM Unit) (finish : List Pending → EvalM Value → List Arg → EvalM Unit) (v : Value) :
    endWritten call args k vs drop finish v = (do destroyWritten call (writtenTemps vs); drop; finish [] (pure v) []) := by
  have none : (args.all fun a => (tempsIn a).isEmpty) = true := by
    induction args with
    | nil => rfl
    | cons a args ih =>
      rw [tempsList, List.append_eq_nil_iff] at fills
      rw [List.all_cons, fills.1, ih fills.2]
      rfl
  unfold endWritten
  rw [none]
  rfl

end MojoGrimoire.Soundness
