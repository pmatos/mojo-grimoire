import MojoGrimoire.Check.KeepStmt

/-!
The simple statements of plain operands keep what `Steady` observes, but
for the variable they write: an expression statement, a `print`, an
assignment of a variable, and, in a function with no origin, a `return`. A declaration with a plain
initializer, or a literal of plain elements, keeps every record before it
adds its own.
The drops proof of #34 step 5 (`34-5d-drops`) and #35 step 3 are to
build on this module once they extend the statement induction of
`MojoGrimoire.Check.KeepBlock` to the statements they admit that are not
plain yet, such as moves, method calls and field writes.
-/

namespace MojoGrimoire.Check.Untouched

open MojoGrimoire.Core ElaborationFrame CallInput TypeCleanup

/-- A literal of a list type whose elements are plain. -/
def plainLiteral : Expr → Bool
  | .list (.list _) es => plainArgs es
  | _ => false

/-- An initializer that is plain or a literal of plain elements. -/
def plainInit : Option Expr → Bool
  | none => true
  | some e => plainExpr e || plainLiteral e

theorem plainExpr_wrongIntLiteral {e : Expr} (plain : plainExpr e = true) : wrongIntLiteral e = none := by
  cases e <;> first | rfl | simp [plainExpr] at plain

theorem plainExpr_listUnknown {e : Expr} (plain : plainExpr e = true) : listUnknown e = false := by
  cases e <;> first | rfl | simp [plainExpr] at plain

/-- A check that sets a state, reads, and sets back the state it read. -/
theorem Preserves.setAround {α β view : Type} {observe : State → view} (f : State → State) (act : CheckM α)
    (cont : PUnit → CheckM β) (tail : ∀ u, Preserves observe (cont u)) :
    Preserves observe (get >>= fun s => set (f s) >>= fun _ => act >>= fun _ => set s >>= cont) := by
  intro s out b run
  obtain ⟨_, _, got, rest⟩ := bind_success run
  cases got
  obtain ⟨_, _, _, rest⟩ := bind_success rest
  obtain ⟨_, _, _, rest⟩ := bind_success rest
  obtain ⟨_, _, set, last⟩ := bind_success rest
  cases set
  exact tail _ _ _ _ last

macro_rules | `(tactic| keep_bind_leaf) => `(tactic| ((with_reducible apply Preserves.setAround) <;> intros))

theorem Preserves.discard {α view : Type} {observe : State → view} {act : CheckM α}
    (kept : Preserves observe act) : Preserves observe (discard act) := by
  have unfolded : (Functor.discard act : CheckM PUnit) = act >>= fun _ => pure PUnit.unit := by
    simp only [Functor.discard, map_const, Function.comp_apply, bind_pure_comp]
  rw [unfolded]
  exact kept.bind fun _ => Preserves.pure _

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible apply Preserves.discard)

theorem listLiteral_vars (prog : Program) {u : Ty} {es : List Expr} (plain : plainArgs es = true)
    (asRef late : Bool) (target : Option Place) (arg : Bool) :
    SameVars (checkExprAs prog asRef (.list (.list u) es) late target arg) := by
  obtain ⟨_, sc, _, _⟩ := argsKept prog es plain
  have clean := plainArgs_clean prog es plain
  rw [checkExprAs.eq_def]
  keep_steps
  all_goals (rw [finishGetterLoads_clean prog _ _ clean]; exact Preserves.pure _)

theorem initKept (prog : Program) {e : Expr} (plain : plainInit (some e) = true) :
    wrongIntLiteral e = none ∧ ∀ asRef late target arg, SameVars (checkExprAs prog asRef e late target arg) := by
  simp only [plainInit, Bool.or_eq_true] at plain
  rcases plain with plain | literal
  · exact ⟨plainExpr_wrongIntLiteral plain, (exprKept prog e plain).checked⟩
  · cases e with
    | list t es =>
      cases t with
      | list u => exact ⟨rfl, listLiteral_vars prog (by simpa [plainLiteral] using literal)⟩
      | _ => simp [plainLiteral] at literal
    | _ => simp [plainLiteral] at literal

/-- A value converted to an expected type (`valueAt`) keeps what its check
by reference keeps: a function's name is checked by reference as the
lookup of its type, which the conversion only compares. -/
theorem valueAt_preserves {view : Type} {observe : State → view} (prog : Program) (t : Ty)
    {e : Expr} {value : CheckM Ty} (checked : Preserves observe (checkExprAs prog true e))
    (valued : Preserves observe value) : Preserves observe (valueAt prog t e value) := by
  cases e with
  | funRef f =>
    rw [checkExprAs.eq_def] at checked
    exact Preserves.bind checked fun _ => Preserves.pure _
  | _ => exact valued

theorem checkInitValue_preserves {view : Type} {observe : State → view} (prog : Program) (t : Ty)
    {e : Expr} {value : CheckM Ty} (noWrong : wrongIntLiteral e = none)
    (checked : Preserves observe (checkExprAs prog true e)) (valued : Preserves observe value) :
    Preserves observe (checkInitValue prog t e value) := by
  have converted := valueAt_preserves prog t checked valued
  unfold checkInitValue
  rw [noWrong]
  keep_steps

theorem checkDeclInput_vars (prog : Program) (y : Name) (t : Ty) {init : Option Expr}
    (plain : plainInit init = true) : SameVars (checkDeclInput prog y t init) := by
  cases init with
  | none => unfold checkDeclInput; keep_steps
  | some e =>
    obtain ⟨noWrong, checked⟩ := initKept prog plain
    have value : SameVars (checkExpr prog e) := checked _ _ _ _
    have initial : SameVars (checkInitValue prog t e (checkExpr prog e)) :=
      checkInitValue_preserves prog t noWrong (checked _ _ _ _) value
    simp only [checkDeclInput]
    keep_steps
    all_goals (cases ‹(t, some e) = (_, some _)›; exact value)

/-- The typed discard of a plain initializer, or of none, keeps the
variables: it declares nothing (#401). -/
theorem checkDiscardDecl_vars (prog : Program) (t : Ty) {init : Option Expr}
    (plain : plainInit init = true) : SameVars (checkDiscardDecl prog t init) := by
  cases init with
  | none => unfold checkDiscardDecl; keep_steps
  | some e =>
    obtain ⟨noWrong, checked⟩ := initKept prog plain
    have value : SameVars (checkExprAs prog true e) := checked _ _ _ _
    have initial : SameVars (checkInitValue prog t e (checkExprAs prog true e)) :=
      checkInitValue_preserves prog t noWrong value value
    simp only [checkDiscardDecl]
    keep_steps

theorem checkAssign_steady (prog : Program) {x y : Name} {e : Expr} (plain : plainExpr e = true)
    (other : y ≠ x) : Steady x (checkAssign prog (.var y) e) := by
  obtain ⟨ec, _, _, _, _⟩ := exprKept prog e plain
  have self : rejectBinarySelf prog (.var y) e = pure () := by
    unfold rejectBinarySelf
    split <;> simp [plainIndices]
  have declaration : Steady x (rejectDeclaration prog y e) := fun s _ _ ok =>
    absurd ok (rejectDeclaration_fails prog y e s _)
  unfold checkAssign
  simp only [self, pure_bind, rejectSetterOnly, rejectSubscriptTarget, valueSubscript, checkIndices_var,
    plainExpr_listUnknown plain, plainExpr_wrongIntLiteral plain, Option.isSome_none,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  keep_steps
  all_goals (apply setVar_steady; simp_all [splitPlace])

theorem checkReturnValue_steady (prog : Program) {x : Name} {e : Expr} (plain : plainExpr e = true)
    (moved : ∀ y, e = .place (.var y) → y ≠ x) : Steady x (checkReturnValue prog e) := by
  obtain ⟨ec, _, _, _, _⟩ := exprKept prog e plain
  rw [checkReturnValue.eq_def]
  unfold checkExpr
  keep_steps
  all_goals first
    | exact transferPlace_steady prog (q := .var _) (moved _ rfl)
    | (unfold copyPlace; keep_steps)

theorem locateReads_readonly (prog : Program) : (p : Place) → ReadOnly (locateReads prog p)
  | .var _ => Preserves.pure _
  | .field p _ => locateReads_readonly prog p
  | .index p _ | .transferred p => by
    have h := locateReads_readonly prog p
    simp only [locateReads]
    keep_steps

theorem checkSetter_readonly (prog : Program) (e : Expr) : ReadOnly (checkSetter prog e) := by
  unfold checkSetter
  keep_steps

macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (locateReads_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible exact (checkSetter_readonly _ _).observed)
macro_rules | `(tactic| keep_leaf) => `(tactic| with_reducible rfl)

theorem checkPrintArg_vars (prog : Program) {e : Expr} (plain : plainExpr e = true) :
    SameVars (checkPrintArg prog e) := by
  obtain ⟨ec, _, _, _, ei⟩ := exprKept prog e plain
  rw [checkPrintArg.eq_def]
  keep_steps
  all_goals simp [plainExpr] at plain

theorem checkSimple_expr_vars (prog : Program) (sig : FunDecl) {e : Expr} (plain : plainExpr e = true) :
    SameVars (checkSimple prog sig (.expr e)) := by
  obtain ⟨ec, _, _, _, ei⟩ := exprKept prog e plain
  rw [checkSimple_expr]
  keep_steps
  all_goals first | rfl | exact ec _ _ _ _ | simp [plainExpr] at plain

theorem checkSimple_print_vars (prog : Program) (sig : FunDecl) {args : List Expr}
    (plain : plainArgs args = true) : SameVars (checkSimple prog sig (.print args)) := by
  have clean := plainArgs_clean prog args plain
  rw [checkSimple_print, finishGetterLoads_clean prog _ _ clean, forM_checkPrintLiteralDrops_plain prog plain]
  keep_steps
  all_goals exact checkPrintArg_vars prog ((plainArgs_iff args).mp plain _ (Subtype.property _))

theorem checkSimple_ret_steady (prog : Program) (sig : FunDecl) {x : Name} {value : Option Expr}
    (noOrigin : sig.origin = none) (plain : value.all plainExpr = true)
    (moved : ∀ y, value = some (.place (.var y)) → y ≠ x)
    (self : (sig.result == .noneType && sig.params.head?.any (·.conv == .out)) = true →
      value.isSome = true → "self" ≠ x) :
    Steady x (checkSimple prog sig (.ret value)) := by
  have leave : Steady x (modify fun s : State => {s with live := false}) :=
    Preserves.modify fun _ => rfl
  cases value with
  | none => simp only [checkSimple]; keep_steps
  | some e =>
    simp only [Option.all_some] at plain
    have init : ∀ t, Steady x (checkInitValue prog t e (checkReturnValue prog e)) := fun t =>
      checkInitValue_preserves prog t (plainExpr_wrongIntLiteral plain)
        (((exprKept prog e plain).checked _ _ _ _).steady x)
        (checkReturnValue_steady prog plain fun y eq => moved y (by rw [eq]))
    simp only [checkSimple, noOrigin]
    split
    · keep_steps
    · split
      · exact (checkAssign_steady prog plain (self ‹_› rfl)).bind fun _ => by keep_steps
      · exact (init _).bind fun _ => by keep_steps

end MojoGrimoire.Check.Untouched
