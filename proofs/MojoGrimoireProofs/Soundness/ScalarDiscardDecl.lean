import MojoGrimoireProofs.Soundness.ScalarCall
import MojoGrimoireProofs.Soundness.ListMethodRun
import MojoGrimoireProofs.Soundness.ListMethodCheck
import MojoGrimoireProofs.Soundness.ListMethodStmt
import MojoGrimoireProofs.Soundness.ListLiteral
import MojoGrimoireProofs.Soundness.ListDeclCheck
import MojoGrimoireProofs.Soundness.ScalarSimple

/-!
The typed discard `_: T = e` of the fragment binds nothing (#401). It runs
as `_ = e`: a place is only located, and any other value is evaluated and
destroyed. `_: T` without a value runs nothing. Its check reads the state:
the scope keeps its names, and a list that a `pop` changes keeps its
frame.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp
open ScalarStmtCheck ScalarCheck

/-- `_: T = e` runs as `_ = e`, and `_: T` as nothing. -/
theorem execStmt_discardDecl {prog : Program} {n : Nat} {refs : Bool} {env : Env} {t : Ty}
    {init : Option Expr} (plain : ∀ e, init = some e → PlainValue e) :
    execStmt prog (n + 1) refs env (.decl "_" t init) =
      nested 1 (discardDeclWith (placeResult prog n env) (evalResult prog n env · false true) (destroy prog n) env
        init) := by
  have made : (Stmt.decl "_" t init).unmade? = none := by
    cases init with
    | none => rfl
    | some e => exact (plain e rfl).decl "_" t
  rw [execStmt, made]
  simp

/-- A statement keeps its scope when it runs exactly as one that does. -/
theorem RunsStmt.ofSameExec {prog : Program} {res : Ty} {before after : List VarState} {live : Bool}
    {s s' : Stmt} (same : ∀ fuel env, execStmt prog fuel false env s = execStmt prog fuel false env s')
    (runs : RunsStmt prog res before after live s') : RunsStmt prog res before after live s := by
  intro fuel env m calls frame
  rw [same]
  exact runs fuel env m calls frame

/-- `_: T` runs as `pass`. -/
theorem execStmt_discardBlank {prog : Program} {fuel : Nat} {refs : Bool} {env : Env} {t : Ty} :
    execStmt prog fuel refs env (.decl "_" t none) = execStmt prog fuel refs env .pass := by
  cases fuel with
  | zero => simp [execStmt]
  | succ n =>
    rw [execStmt_discardDecl (init := none) (by intro _ eq; cases eq)]
    simp [execStmt, discardDeclWith, Stmt.unmade?]

/-- `_: T = p`, for a place `p`, runs as `p` on a line of its own: `p` is
only located. -/
theorem execStmt_discardPlace {prog : Program} {fuel : Nat} {refs : Bool} {env : Env} {t : Ty}
    {p : Place} :
    execStmt prog fuel refs env (.decl "_" t (some (.place p))) =
      execStmt prog fuel refs env (.expr (.place p)) := by
  cases fuel with
  | zero => simp [execStmt]
  | succ n =>
    rw [execStmt_discardDecl (by intro _ eq; cases eq; exact ⟨fun _ _ _ _ eq => (by cases eq), rfl⟩), execStmt_expr_place_succ]
    simp [discardDeclWith, discardWith]

/-- `_: T` without a value keeps its scope. -/
theorem RunsStmt.discardBlank (prog : Program) (res t : Ty) (vars : List VarState) :
    RunsStmt prog res vars vars true (.decl "_" t none) :=
  RunsStmt.ofSameExec (fun _ _ => execStmt_discardBlank) (RunsStmt.pass prog res vars)

/-- `_: T = e`, for an `e` that is no place, keeps its scope when `e`
gives a value whose destruction changes nothing. -/
theorem RunsStmt.discardValue {prog : Program} {res t : Ty} {vars : List VarState} {e : Expr}
    (notPlace : ∀ p, e ≠ .place p) (plain : PlainValue e)
    (value : ∀ fuel env (m : Machine), SafeCalls prog fuel → ScalarFrame prog m.store vars env →
      Executes (evalResult prog fuel env e false true) m (fun r store =>
        (∃ v, r = .value v ∧ ∀ k (mm : Machine), Executes (destroy prog k v) mm (fun _ s => s = mm.store)) ∧
        ScalarFrame prog store vars env ∧ Confined env env m.store store)) :
    RunsStmt prog res vars vars true (.decl "_" t (some e)) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    rw [execStmt_discardDecl (by rintro _ ⟨⟩; exact plain)]
    apply Executes.nested 1
    have shape : discardWith (placeResult prog n env) (evalResult prog n env · false true) (destroy prog n) e =
        (do if let .value v ← evalResult prog n env e false true then destroy prog n v) := by
      cases e <;> first | rfl | exact absurd rfl (notPlace _) | exact absurd rfl (plain.kept _ _ _ _)
    simp only [discardDeclWith, shape, bind_assoc]
    refine (value n env m (calls.mono (Nat.le_succ n)) frame).bind ?_
    rintro r s ⟨⟨v, rfl, gone⟩, after, confined⟩
    refine (gone n s).bind ?_
    intro _ s' same
    exact Executes.pure (by rw [same]; exact ScopePost.same after rfl confined)

/-- `_: T = p`, for a place `p` that is no element, only locates `p`. -/
theorem RunsStmt.discardPlace {prog : Program} {res t u : Ty} {vars : List VarState} {p : Place}
    {strict : Prop} (typed : ScalarTypedAs prog strict vars (.place p) u)
    (notElem : ∀ q i, p ≠ .index q i) :
    RunsStmt prog res vars vars true (.decl "_" t (some (.place p))) :=
  RunsStmt.ofSameExec (fun _ _ => execStmt_discardPlace) (RunsStmt.exprPlace typed notElem)

/-- `_: T = xs[i]` locates the element, which evaluates its index. -/
theorem RunsStmt.discardElem {prog : Program} {res t u : Ty} {vars : List VarState} {x : Name} {i : Expr}
    (typed : ScalarTyped prog vars (.place (.index (.var x) i)) u) :
    RunsStmt prog res vars vars true (.decl "_" t (some (.place (.index (.var x) i)))) :=
  RunsStmt.ofSameExec (fun _ _ => execStmt_discardPlace) (RunsStmt.exprElem typed)

/-- `_: T = e`, for a scalar expression `e` that is no place, evaluates
`e` and destroys its scalar value. -/
theorem RunsStmt.discardExpr {prog : Program} {res t u : Ty} {vars : List VarState} {P : List (Name × Ty)}
    {e : Expr} (typed : ScalarTyped prog vars e u) (expr : opExpr prog P e = true)
    (place : ∀ q, e ≠ .place q) :
    RunsStmt prog res vars vars true (.decl "_" t (some e)) :=
  RunsStmt.discardValue place typed.plain.1 fun fuel env _ calls frame => by
    rw [(standing_same prog env fuel e typed.plain.1.kept typed.plain.2).2]
    exact (frame.eval calls typed (typed.valueTy (opExpr_notConstruct expr))).result.weaken
      fun _ _ ⟨returned, grown⟩ => by
        obtain ⟨v, rfl, hv⟩ := returned
        exact ⟨⟨v, rfl, fun k mm => destroy_returned ⟨v, rfl, hv⟩ prog k mm⟩, frame.overwrite grown,
          Confined.ofOverwrites grown⟩

/-- `_: T = xs.pop(...)` changes the list and destroys its scalar result. -/
theorem RunsStmt.discardMutation {prog : Program} {res t u : Ty} {vars : List VarState} {e : Expr}
    {strict : Prop} (typed : ListMutation prog strict vars e u) (live : strict) :
    RunsStmt prog res vars vars true (.decl "_" t (some e)) := by
  have method : ∃ x name args, e = .method (.var x) name args := by
    cases typed <;> exact ⟨_, _, _, rfl⟩
  obtain ⟨x, name, args, rfl⟩ := method
  exact RunsStmt.discardValue (fun _ h => by cases h) typed.plain.1 fun fuel env _ calls frame => by
    rw [(standing_same prog env fuel _ typed.plain.1.kept typed.plain.2).2]
    exact (typed.eval live frame calls false).weaken fun _ _ ⟨returned, after, confined⟩ => by
      obtain ⟨v, rfl, hv⟩ := returned
      exact ⟨⟨v, rfl, fun k mm => destroy_returned ⟨v, rfl, hv⟩ prog k mm⟩, after, confined⟩

/-- `_: List[u] = [...]` builds the list and destroys it. -/
theorem RunsStmt.discardList {prog : Program} {res t u : Ty} {vars : List VarState} {es : List Expr}
    (elem : u = .int ∨ u = .bool) (typed : ∀ e ∈ es, ScalarTyped prog vars e u) :
    RunsStmt prog res vars vars true (.decl "_" t (some (.list (.list u) es))) :=
  RunsStmt.discardValue (fun _ h => by cases h) ⟨fun _ _ _ _ eq => (by cases eq), rfl⟩ fun fuel env m calls frame => by
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [evalResult]
      refine Executes.nested 1 ((evalListLiteral frame elem typed (calls.mono (Nat.le_succ n)) true).bind ?_)
      rintro v s ⟨lv, grown⟩
      exact Executes.pure ⟨⟨v, rfl, fun k mm => (destroyLocal lv prog k mm).executes.weaken fun _ _ h => h.2⟩,
        frame.overwrite grown, Confined.ofOverwrites grown⟩

/-- A successful check of `_: T = e` or `_: T`, for a type `T` that may be
declared, reads the state, and its value meets what its check gives. -/
theorem checkedDiscardDecl {prog : Program} {sig : FunDecl} {s s' : Check.State} {t : Ty}
    {init : Option Expr} {Q : Expr → Prop} (known : (t == .unknown) = false)
    (visible : rejectTypeName prog t = pure ()) (declarable : declarableTy prog t = true)
    (value : ∀ e, init = some e → CheckReads (checkInitValue prog t e (checkExprAs prog true e)) s (fun _ => Q e))
    (ok : (checkSimple prog sig (.decl "_" t init)).run s = .ok ((), s')) :
    s' = {s with changes := s'.changes} ∧ ∀ e, init = some e → Q e := by
  have reads : CheckReads (checkDiscardDecl prog t init) s (fun _ => ∀ e, init = some e → Q e) := by
    cases init with
    | none =>
      unfold checkDiscardDecl
      simp only [known, Bool.false_eq_true, ↓reduceIte, visible, declarable, pure_bind]
      exact CheckReads.pure _ (by intro e h; cases h)
    | some e =>
      unfold checkDiscardDecl
      simp only [visible, declarable, ↓reduceIte, pure_bind]
      exact (value e rfl).weaken fun _ h e' eq => by cases eq; exact h
  simp only [checkSimple, beq_self_eq_true, ↓reduceIte] at ok
  exact reads s.changes () s' ok

/-- A checked typed discard of the fragment keeps its scope: its check
binds nothing, and it runs as `_ = e`. -/
theorem checkedDiscardDeclStmt {L R : List Name} {P : List (Name × Ty)} {prog sig res s s' t init}
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars)
    (scalar : opStmt prog L R P (.decl "_" t init) = true)
    (ok : (checkSimple prog sig (.decl "_" t init)).run s = .ok ((), s')) :
    CheckedScalarStmt prog L R P res (.decl "_" t init) s s' := by
  have finish : ∀ {Q : Expr → Prop}, (t == .unknown) = false → rejectTypeName prog t = pure () →
      declarableTy prog t = true →
      (∀ e, init = some e → CheckReads (checkInitValue prog t e (checkExprAs prog true e)) s (fun _ => Q e)) →
      (Strict s → (∀ e, init = some e → Q e) → RunsStmt prog res s.vars s.vars true (.decl "_" t init)) →
      CheckedScalarStmt prog L R P res (.decl "_" t init) s s' := by
    intro Q known visible declarable value runs
    obtain ⟨same, given⟩ := checkedDiscardDecl known visible declarable value ok
    rw [same]
    exact .ofScope locals rfl (fun strict => runs strict given) (ScalarChanges.unchanged _) rfl rfl rfl
  rcases (opStmt_decl scalar).2 with ⟨_, literal | blank⟩ | ⟨_, ty, expr⟩
  · obtain ⟨u, es, rfl, rfl, elem, avoid, fields⟩ := opListInit_parts literal
    exact finish (Q := fun _ => ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) rfl
      (list_visible prog elem) (list_declarable prog elem false)
      (by rintro _ ⟨⟩; exact checkedListInitValue mode fragment locals.noTemps locals.access elem fields avoid true)
      fun strict typed => RunsStmt.discardList elem fun e mem => (typed _ rfl e mem).strict strict
  · obtain ⟨u, rfl, rfl, elem⟩ := opBlankListDecl_parts blank
    exact finish (Q := fun _ => True) rfl (list_visible prog elem) (list_declarable prog elem false) (by rintro _ ⟨⟩)
      fun _ _ => RunsStmt.discardBlank prog res _ s.vars
  · have known : (t == .unknown) = false := by rcases ty with rfl | rfl <;> rfl
    have visible := scalar_visible prog ty
    have declarable := scalar_declarable prog ty
    cases init with
    | none =>
      exact finish (Q := fun _ => True) known visible (declarable false) (by rintro _ ⟨⟩)
        fun _ _ => RunsStmt.discardBlank prog res _ s.vars
    | some e =>
      rcases expr e rfl with plain | pop
      · refine finish (Q := fun e => ScalarTypedAs prog (Strict s) s.vars e t) known visible (declarable false)
          (fun _ eq => by
            cases eq
            exact checkedScalarInitValue t mode fragment locals.noTemps locals.access plain.1 plain.2 true) ?_
        intro strict given
        have typed := (given e rfl).strict strict
        by_cases place : ∃ p, e = .place p
        · obtain ⟨p, rfl⟩ := place
          by_cases elemP : ∃ q i, p = .index q i
          · obtain ⟨q, i, rfl⟩ := elemP
            obtain ⟨x, rfl⟩ : ∃ x, q = .var x := by
              cases q with
              | var x => exact ⟨x, rfl⟩
              | _ => have h := plain.1; simp [opExpr, fieldRead] at h
            exact RunsStmt.discardElem typed
          · exact RunsStmt.discardPlace typed fun q i eq => elemP ⟨q, i, eq⟩
        · exact RunsStmt.discardExpr typed plain.1 fun q hq => place ⟨q, hq⟩
      · obtain ⟨recv, args, rfl, -, -⟩ := opListPop_args pop
        exact finish (Q := fun e => ListMutation prog (Strict s) s.vars e t) known visible (declarable false)
          (by
            rintro _ ⟨⟩
            exact checkedListMutationInit t (checkedOpListPop (s := booked s _) ⟨mode.phase, mode.quiet⟩ fragment locals pop true)
              (by rcases ty with rfl | rfl <;> rfl))
          fun strict given => RunsStmt.discardMutation (given _ rfl) strict

end MojoGrimoire.Soundness
