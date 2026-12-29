import MojoGrimoireProofs.Soundness.ScalarDeclCheck
import MojoGrimoireProofs.Check.OperatorNames

/-!
Checking the declaration of a list local, `var xs: List[u] = [e₁, …, eₙ]`
or `List[u]()`, with `u` an `Int` or a `Bool` and elements that are
expressions of the fragment. The literal is checked as the initializer of
the list: each element as an owned argument of the type `u`, then each
place it reads again once every element is evaluated. Success types every
element at `u`, and the declaration adds the list, initialized, to the
variables.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck

/-- A literal of scalar elements moves no place. -/
theorem literalTransfers_scalar {prog : Program} {P : List (Name × Ty)} :
    ∀ {es : List Expr}, (∀ e ∈ es, opExpr prog P e = true) → literalTransfers es = []
  | [], _ => rfl
  | e :: es, exprs => by
    have tail := literalTransfers_scalar (es := es) fun x mem => exprs x (List.mem_cons_of_mem _ mem)
    have head := exprs e List.mem_cons_self
    cases e <;> simp_all [literalTransfers, opExpr]

/-- No scalar element of a literal has cleanup until a getter is called. -/
theorem scalarElementsClean (prog : Program) {P : List (Name × Ty)} {es : List Expr}
    (exprs : ∀ e ∈ es, opExpr prog P e = true) : gettersHaveCleanup prog es = false :=
  ScalarCheck.scalarGettersCleanup prog
    (opActuals_of_args ((opArgs_eq_all prog P es).trans
      (List.all_eq_true.mpr fun e mem => opArg_of_expr (exprs e mem))) [])

/-- Reading again the places that the elements of a literal read, whether
the literal stands or not, reads the state. -/
theorem recheckBuiltReads (prog : Program) (es : List Expr) (ls : List (List Place × Nat)) (s : Check.State) :
    CheckReads (recheckBuilt prog es ls) s (fun _ => True) :=
  CheckReads.bind (CheckReads.get s) fun _ _ => ScalarCheck.recheckLocsReads prog s _

/-- A literal of scalar elements is loaded with no late getter and moves
nothing, so that its load reads the state and gives its type. -/
theorem loadStandingReads (prog : Program) {P : List (Name × Ty)} {es : List Expr}
    (exprs : ∀ e ∈ es, opExpr prog P e = true) (late : Bool) (t : Ty) (s : Check.State) :
    CheckReads (loadStanding prog es (loadLiteral prog late es t)) s (· = t) := by
  have load : CheckReads (loadLiteral prog late es t) s (· = t) := by
    unfold loadLiteral
    cases late
    · apply CheckReads.bind (CheckReads.get s)
      intro st _
      have clean : gettersHaveCleanup prog (if st.standing then es.filter (!builtInTurn ·) else es) = false := by
        split
        · exact scalarElementsClean prog fun e mem => exprs e (List.mem_filter.mp mem).1
        · exact scalarElementsClean prog exprs
      simp only [finishGetterLoads, clean, Bool.false_eq_true, ite_false]
      exact CheckReads.pure _ rfl
    · exact CheckReads.pure _ rfl
  unfold loadStanding
  rw [literalTransfers_scalar exprs]
  apply CheckReads.bind load
  rintro _ rfl
  apply CheckReads.bind (CheckReads.get s)
  intro st _
  split <;> exact CheckReads.pure _ rfl

/-- Checking a list literal of scalar elements of the type `List[u]`, as a
value, reads the state and types each element at `u` and the literal at
its type. -/
theorem checkedListLiteral {prog : Program} {s : Check.State} {u : Ty} {es : List Expr} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars)
    (elem : u = .int ∨ u = .bool) (exprs : ∀ e ∈ es, opExpr prog P e = true)
    (avoid : ∀ e ∈ es, opListUses prog L e = true) (asRef : Bool := false) :
    CheckReads (checkExprAs prog asRef (.list (.list u) es)) s
      (fun t => t = .list u ∧ ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) := by
  rw [checkExprAs] <;> try (solve | (intros; contradiction))
  apply CheckReads.plainly
  rw [checkLiteral] <;> try (solve | (intros; contradiction))
  apply CheckReads.typedOrder
  have literal : CheckReads (literalElem prog (.init (.list u)) (.list u) es.length) s (fun w => w = u) := by
    intro c a s' ok
    rcases elem with rfl | rfl <;> cases ok <;> exact ⟨rfl, rfl⟩
  apply CheckReads.bind literal
  intro w hw
  subst w
  have movable : lacksBound prog u "Movable" = false := by rcases elem with rfl | rfl <;> rfl
  simp only [movable, Bool.and_false, Bool.false_eq_true, ite_false]
  have params : ∀ prm ∈ es.map (fun _ => (⟨.owned, "value", u⟩ : Param)), ArgParam prog prm := by
    intro prm mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact ArgParam.owned rfl (by rcases elem with rfl | rfl <;> exact ⟨rfl, rfl⟩)
  have fields : ∀ e ∈ es, opArg prog P e = true := fun e mem => opArg_of_expr (exprs e mem)
  have args := ScalarCheck.scalarArguments fragment locals (.init (.list u)) (callee := typeName (.list u))
    list_ordinary .operand nofun
    es.length es.length _ es params (by
      intro prm mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rcases elem with rfl | rfl <;> exact nofun) fields (NoMutableElement.owned (by
      intro prm mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
      rfl)) (fun a mem k ref =>
      checkedScalarExpr (s := booked s k) ⟨mode.phase, mode.quiet⟩ fragment noTemps locals (exprs a mem) (avoid a mem) ref) rfl
  apply CheckReads.bind (P := fun _ => True)
  · rcases elem with rfl | rfl <;> exact CheckReads.pure _ trivial
  intro _ _
  apply CheckReads.bind args
  rintro ls ⟨length, typed⟩
  apply CheckReads.bind (recheckBuiltReads prog es ls s)
  intro _ _
  apply CheckReads.bind (loadStandingReads prog exprs false (.list u) s)
  rintro _ rfl
  have nowhere : reachesNothing (.list u) = true := by rcases elem with rfl | rfl <;> rfl
  rw [Check.reachWhen_plain prog nowhere]
  refine CheckReads.pure _ ⟨rfl, fun e mem => ?_⟩
  obtain ⟨prm, hp⟩ := exists_zip_of_mem_left
    (ys := es.map fun _ => (⟨.owned, "value", u⟩ : Param)) (by simp) mem
  have hprm := (typed e prm hp).1
  have : prm = ⟨.owned, "value", u⟩ := by
    have := (List.of_mem_zip hp).2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp this
    rfl
  subst this
  exact hprm

theorem list_visible (prog : Program) {u : Ty} (elem : u = .int ∨ u = .bool) :
    rejectTypeName prog (.list u) = pure () := by
  rcases elem with rfl | rfl <;> rfl

theorem list_declarable (prog : Program) {u : Ty} (elem : u = .int ∨ u = .bool) (held : Bool) :
    declarableTy prog (.list u) held = true := by
  rcases elem with rfl | rfl <;> rfl

/-- A list literal of scalar elements initializes a `List[u]`, whether its
value is checked as a value or by reference: the check reads the state
and types each element at `u`. -/
theorem checkedListInitValue {prog : Program} {s : Check.State} {u : Ty} {es : List Expr} {L R : List Name} {P : List (Name × Ty)}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars)
    (elem : u = .int ∨ u = .bool) (exprs : ∀ e ∈ es, opExpr prog P e = true)
    (avoid : ∀ e ∈ es, opListUses prog L e = true) (asRef : Bool) :
    CheckReads (checkInitValue prog (.list u) (.list (.list u) es) (checkExprAs prog asRef (.list (.list u) es))) s
      (fun _ => ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) := by
  unfold checkInitValue
  apply CheckReads.bind (ScalarCheck.convertLiteral_reads prog _ _ s)
  intro _ _
  simp only [wrongIntLiteral, standingLiteral]
  refine CheckReads.bind (P := fun _ => ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) ?_ fun _ typed =>
    (ScalarCheck.convertPointerReads (by rcases elem with rfl | rfl <;> rfl) _ s).weaken fun _ _ => typed
  apply ScalarCheck.standingReads
  apply CheckReads.typedFirst
  have retry := ScalarCheck.resultCopyRetry (s := booked s ⟨s.slotted, s.slotFrom, true, s.owed⟩) (e := .list (.list u) es)
    (Q := fun t => t = .list u ∧ ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) .call (.list u)
    (fun r => if r = true then checkExprAs prog true (.list (.list u) es)
      else checkExprAs prog asRef (.list (.list u) es)) (pure true)
    (fun t typed => by rw [typed.1]; rfl)
    (checkedListLiteral (s := booked s _) ⟨mode.phase, mode.quiet⟩ fragment noTemps locals elem exprs avoid asRef)
  exact CheckReads.catchAll (CheckReads.copyLast (retry.weaken fun _ h => h.2)) fun err => by
    split <;> exact CheckReads.fail _

/-- A successful list declaration extends exactly the old checker state,
but for the changes its literal records, and its literal's elements have
typing derivations at the element type. -/
theorem checkedListDecl {prog : Program} {sig : FunDecl} {s s' : Check.State}
    {x : Name} {u : Ty} {es : List Expr} {L R : List Name} {P : List (Name × Ty)}
    (named : x ≠ "_") (mode : ScalarMode s) (fragment : OpFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false)
    (locals : LocalVars L R P s.vars)
    (elem : u = .int ∨ u = .bool) (exprs : ∀ e ∈ es, opExpr prog P e = true)
    (avoid : ∀ e ∈ es, opListUses prog L e = true)
    (ok : (checkSimple prog sig (.decl x (.list u) (some (.list (.list u) es)))).run s = .ok ((), s')) :
    (∀ v ∈ s.vars, v.name ≠ x) ∧ (∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) ∧
    s' = {s with vars := scalarLocal x (.list u) true :: s.vars, changes := s'.changes} := by
  obtain ⟨fresh, typed, state⟩ := checkedDecl
    (Q := fun _ => ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) (errorEdges_quiet mode.quiet).2.2.2 named (list_visible prog elem)
    (list_declarable prog elem) rfl rfl (by rcases elem with rfl | rfl <;> rfl) (by rintro _ ⟨⟩ _; rfl) (by
      rintro _ ⟨⟩
      exact checkedListInitValue mode fragment noTemps locals elem exprs avoid false) ok
  exact ⟨fresh, typed _ rfl, state⟩

end MojoGrimoire.Soundness
