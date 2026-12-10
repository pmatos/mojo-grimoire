import MojoGrimoire.Soundness.ScalarCall
import MojoGrimoire.Soundness.ListMethodRun
import MojoGrimoire.Soundness.ListMethodCheck
import MojoGrimoire.Soundness.ListMethodStmt
import MojoGrimoire.Soundness.ListLiteral
import MojoGrimoire.Soundness.ListDeclCheck
import MojoGrimoire.Soundness.ScalarSimple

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
    {init : Option Expr} :
    execStmt prog (n + 1) refs env (.decl "_" t init) =
      nested 1 (discardDeclWith (placeRef prog n env) (evalResult prog n env) (destroy prog n) env init) := by
  rw [execStmt]
  simp

/-- `_: T` without a value keeps its scope. -/
theorem RunsStmt.discardBlank (prog : Program) (res t : Ty) (vars : List VarState) :
    RunsStmt prog res vars vars true (.decl "_" t none) := by
  apply RunsStmt.ofExec
  intro fuel env m _ frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    rw [execStmt_discardDecl]
    exact (Executes.pure (ScopePost.same frame rfl (Confined.refl env m.store))).nested 1

/-- `_: T = e`, for an `e` that is no place, keeps its scope when `e`
gives a value whose destruction changes nothing. -/
theorem RunsStmt.discardValue {prog : Program} {res t : Ty} {vars : List VarState} {e : Expr}
    (notPlace : ∀ p, e ≠ .place p)
    (value : ∀ fuel env (m : Machine), SafeCalls prog fuel → ScalarFrame prog m.store vars env →
      Executes (evalResult prog fuel env e) m (fun r store =>
        (∃ v, r = .value v ∧ ∀ k (mm : Machine), Executes (destroy prog k v) mm (fun _ s => s = mm.store)) ∧
        ScalarFrame prog store vars env ∧ Confined env env m.store store)) :
    RunsStmt prog res vars vars true (.decl "_" t (some e)) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    rw [execStmt_discardDecl]
    apply Executes.nested 1
    have shape : discardWith (placeRef prog n env) (evalResult prog n env) (destroy prog n) e =
        (do if let .value v ← evalResult prog n env e then destroy prog n v) := by
      cases e <;> first | rfl | exact absurd rfl (notPlace _)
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
    RunsStmt prog res vars vars true (.decl "_" t (some (.place p))) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    rw [execStmt_discardDecl]
    obtain ⟨r, read⟩ := placeRef_read n typed notElem frame
    refine Executes.nested 1 ?_
    simp only [discardDeclWith, discardWith, bind_assoc, pure_bind]
    exact read.bindExec (Executes.pure (ScopePost.same frame rfl (Confined.refl env m.store)))

/-- `_: T = xs[i]` locates the element, which evaluates its index. -/
theorem RunsStmt.discardElem {prog : Program} {res t u : Ty} {vars : List VarState} {x : Name} {i : Expr}
    (typed : ScalarTyped prog vars (.place (.index (.var x) i)) u) :
    RunsStmt prog res vars vars true (.decl "_" t (some (.place (.index (.var x) i)))) := by
  apply RunsStmt.ofExec
  intro fuel env m calls frame
  cases fuel with
  | zero => exact Executes.out m _
  | succ n =>
    rw [execStmt_discardDecl]
    simp only [discardDeclWith, discardWith, bind_assoc, pure_bind]
    cases typed with
    | field _ root => simp [placeRoot] at root
    | @elem _ v u _ found access list _ init index =>
      obtain ⟨loc, es, lookup, slot, typed⟩ := frame.lookupList found access list (init trivial)
      refine Executes.nested 1 ((elemRef lookup (show (varBinding loc v).ref = ⟨loc, []⟩ from rfl) slot typed n
        fun k lt => (frame.eval (calls.mono (by omega)) index (.inl rfl)).value).bind ?_)
      rintro r s ⟨-, grown⟩
      exact Executes.pure (ScopePost.same (frame.overwrite grown) rfl (Confined.ofOverwrites grown))

/-- `_: T = e`, for a scalar expression `e` that is no place, evaluates
`e` and destroys its scalar value. -/
theorem RunsStmt.discardExpr {prog : Program} {res t u : Ty} {vars : List VarState} {P : List (Name × Ty)}
    {e : Expr} (typed : ScalarTyped prog vars e u) (expr : opExpr prog P e = true)
    (place : ∀ q, e ≠ .place q) :
    RunsStmt prog res vars vars true (.decl "_" t (some e)) :=
  RunsStmt.discardValue place fun _ _ _ calls frame =>
    (frame.eval calls typed (typed.valueTy (opExpr_notConstruct expr))).result.weaken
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
  exact RunsStmt.discardValue (fun _ h => by cases h) fun _ _ _ calls frame =>
    (typed.eval live frame calls false).weaken fun _ _ ⟨returned, after, confined⟩ => by
      obtain ⟨v, rfl, hv⟩ := returned
      exact ⟨⟨v, rfl, fun k mm => destroy_returned ⟨v, rfl, hv⟩ prog k mm⟩, after, confined⟩

/-- `_: List[u] = [...]` builds the list and destroys it. -/
theorem RunsStmt.discardList {prog : Program} {res t u : Ty} {vars : List VarState} {es : List Expr}
    (elem : u = .int ∨ u = .bool) (typed : ∀ e ∈ es, ScalarTyped prog vars e u) :
    RunsStmt prog res vars vars true (.decl "_" t (some (.list (.list u) es))) :=
  RunsStmt.discardValue (fun _ h => by cases h) fun fuel env m calls frame => by
    cases fuel with
    | zero => exact Executes.out _ _
    | succ n =>
      rw [evalResult]
      refine Executes.nested 1 ((evalListLiteral frame elem typed (calls.mono (Nat.le_succ n))).bind ?_)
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
    have visible : rejectTypeName prog (.list u) = pure () := by rcases elem with rfl | rfl <;> rfl
    have declarable : declarableTy prog (.list u) = true := by rcases elem with rfl | rfl <;> rfl
    have literal := checkedListLiteral mode fragment locals.noTemps locals.access elem fields avoid true
    refine finish (Q := fun _ => ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) rfl visible declarable
      ?_ fun strict typed => RunsStmt.discardList elem fun e mem => (typed _ rfl e mem).strict strict
    rintro _ ⟨⟩
    unfold checkInitValue
    simp only [wrongIntLiteral]
    apply CheckReads.typedFirst
    have retry := ScalarCheck.resultCopyRetry (e := .list (.list u) es)
      (Q := fun t => t = .list u ∧ ∀ e ∈ es, ScalarTypedAs prog (Strict s) s.vars e u) .call (.list u)
      (fun r => if r = true then checkExprAs prog true (.list (.list u) es)
        else checkExprAs prog true (.list (.list u) es)) (pure true) literal
    exact CheckReads.copyLast (retry.weaken fun _ h => h.2)
  · obtain ⟨u, rfl, rfl, elem⟩ := opBlankListDecl_parts blank
    have visible : rejectTypeName prog (.list u) = pure () := by rcases elem with rfl | rfl <;> rfl
    have declarable : declarableTy prog (.list u) = true := by rcases elem with rfl | rfl <;> rfl
    exact finish (Q := fun _ => True) rfl visible declarable (by rintro _ ⟨⟩)
      fun _ _ => RunsStmt.discardBlank prog res _ s.vars
  · have known : (t == .unknown) = false := by rcases ty with rfl | rfl <;> rfl
    have visible := scalar_visible prog ty
    have declarable := scalar_declarable prog ty
    cases init with
    | none =>
      exact finish (Q := fun _ => True) known visible declarable (by rintro _ ⟨⟩)
        fun _ _ => RunsStmt.discardBlank prog res _ s.vars
    | some e =>
      rcases expr e rfl with plain | pop
      · refine finish (Q := fun e => ScalarTypedAs prog (Strict s) s.vars e t) known visible declarable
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
        exact finish (Q := fun e => ListMutation prog (Strict s) s.vars e t) known visible declarable
          (by rintro _ ⟨⟩; exact checkedListMutationInit t (checkedOpListPop mode fragment locals pop true))
          fun strict given => RunsStmt.discardMutation (given _ rfl) strict

end MojoGrimoire.Soundness
