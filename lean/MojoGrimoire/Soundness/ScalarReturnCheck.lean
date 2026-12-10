import MojoGrimoire.Soundness.ScalarSimple
import MojoGrimoire.Soundness.ScalarScopeCheck
import MojoGrimoire.Soundness.ScalarReturn
import MojoGrimoire.Check.StmtCases

/-!
Checking a `return` in a scalar body. Its value has the body's result
type, and a bare `return` is allowed only in a body whose result type is
`None`. Returning an owned variable moves its value out, which changes
only that variable's initialization; returning a reference reads the
value it points at and moves nothing. Nothing after the `return` is
reachable.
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

/-- Moving an owned scalar out of its variable gives the variable's type
and changes only that variable, keeping its name, type and ownership. -/
theorem transferVar {prog : Program} {s : Check.State} {x : Name} {v : VarState}
    (mode : ScalarMode s) (found : s.vars.find? (·.name == x) = some v) (owned : v.access = .owned) :
    CheckDoes (transferPlace prog (.var x)) s (fun t s' => t = v.ty ∧
      (Strict s → initialized v.uninit [] = true) ∧
      ∃ w : VarState, scalarLayout w = scalarLayout v ∧ s' = {s with vars := setVar.go w s.vars}) := by
  intro t s' ok
  unfold transferPlace at ok
  obtain ⟨t0, mid, inner, rest⟩ := bind_ok ok
  unfold requireTransferable at inner
  rw [bindOk _ (typeOf_var found)] at inner
  have origin : (noOwnOrigin (.var x)).run s = .ok (false, s) := by
    unfold noOwnOrigin
    simp only [splitPlace]
    rw [bindOk _ (lookup_found found), owned]
    rfl
  rw [bindOk _ origin] at inner
  simp only [Bool.false_eq_true, ite_false] at inner
  obtain ⟨u, mid', read, after⟩ := bind_ok inner
  obtain ⟨rfl, same, init⟩ := readPlaceAs mode found (.inl owned) read
  rw [same] at after
  simp only [splitPlace] at after
  rw [bindOk _ (lookup_found found), owned] at after
  simp only [Access.canChange, ite_true] at after
  cases after
  obtain ⟨⟨⟩, mid, moved, last⟩ := bind_ok rest
  unfold markMoved at moved
  simp only [splitPlace] at moved
  rw [bindOk _ (lookup_found found)] at moved
  cases last
  change Except.ok (ε := CheckError) ((), {s with vars := setVar.go _ s.vars}) = _ at moved
  cases moved
  refine ⟨rfl, init, _, ?_, rfl⟩
  rfl

/-- Replacing a variable by one of the same name, type and ownership keeps
the layout of the frame. -/
theorem setVar_layout {w v : VarState} {x : Name} : ∀ {vs : List VarState},
    vs.find? (·.name == x) = some v → scalarLayout w = scalarLayout v →
    (setVar.go w vs).map scalarLayout = vs.map scalarLayout
  | [], found, _ => by simp at found
  | u :: us, found, same => by
    have wname : w.name = v.name := congrArg Prod.fst same
    by_cases h : u.name = x
    · rw [List.find?_cons_of_pos (by simp [h])] at found
      cases found
      simp [setVar.go, wname, same]
    · rw [List.find?_cons_of_neg (by simp [h])] at found
      have vname : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      have differ : (u.name == w.name) = false := by simp [wname, vname, h]
      simp only [setVar.go, differ, Bool.false_eq_true, ite_false, List.map_cons]
      rw [setVar_layout found same]

/-- The facts that checking the value of a `return` gives: the value has
the result type, and the frame keeps its layout and the checker its mode. -/
def ReturnChecked (prog : Program) (s : Check.State) (e : Expr) (target : Ty) (s' : Check.State) : Prop :=
  ScalarTypedAs prog (Strict s) s.vars e target ∧ s'.vars.map scalarLayout = s.vars.map scalarLayout ∧
    s'.live = s.live ∧ s'.phase = s.phase ∧ s'.allChecks = s.allChecks

/-- Checking the value of `return e` for a scalar `e` derives it at the
result type. An owned variable is moved out, and any other value is read. -/
theorem checkedReturnValue {L R : List Name} {P : List (Name × Ty)} {prog : Program} {s : Check.State} {e : Expr} (target : Ty)
    (mode : ScalarMode s) (fragment : OpFunctions prog) (locals : ScalarVars L R P s.vars)
    (h : opExpr prog P e = true) (avoid : opListUses prog L R e = true) :
    CheckDoes (checkInitValue prog target e (checkReturnValue prog e)) s
      (fun _ s' => ReturnChecked prog s e target s') := by
  have plain (eq : checkReturnValue prog e = checkExpr prog e) :
      CheckDoes (checkInitValue prog target e (checkReturnValue prog e)) s
        (fun _ s' => ReturnChecked prog s e target s') := by
    rw [eq]
    exact CheckDoes.ofReads (checkedScalarInitValue target mode fragment locals.noTemps locals.access h avoid)
      fun _ s' eq typed => by rw [eq]; exact ⟨typed, rfl, rfl, rfl, rfl⟩
  match e with
  | .int _ | .bool _ | .call .. | .unary .. | .binary .. | .place (.field ..) | .place (.index ..) =>
    exact plain (Check.checkReturnValue_other prog fun _ h => by cases h)
  | .place (.var x) =>
    change CheckDoes (typedFirst (valueOwn prog (.place (.var x))) (copyLast (resultCopyLast
      (.place (.var x)) .call target fun r =>
        if r then checkExprAs prog true (.place (.var x)) else checkReturnValue prog (.place (.var x))))) s _
    refine CheckDoes.catchAll ?_ ?_
    · refine CheckDoes.copyLast ?_
      unfold resultCopyLast
      refine CheckDoes.bind (Q := fun t s' => ∃ v, s.vars.find? (·.name == x) = some v ∧ t = v.ty ∧
        ReturnChecked prog s (.place (.var x)) v.ty s') ?_ ?_
      · refine CheckDoes.catchAll ?_ ?_
        · change CheckDoes (checkReturnValue prog (.place (.var x))) s _
          intro t s' ok
          unfold checkReturnValue at ok
          cases found : s.vars.find? (·.name == x) with
          | none =>
            have find : (findVar x).run s = .ok (s.vars.find? (·.name == x), s) := rfl
            obtain ⟨v, mid, look, _⟩ := bind_ok ok
            unfold lookup at look
            rw [bindOk _ find, found] at look
            contradiction
          | some v =>
            have mem := List.mem_of_find?_eq_some found
            have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
            rw [bindOk _ (lookup_found found)] at ok
            have copied (free : (v.access == .owned) = false) :
                (checkExprAs prog false (.place (.var x))).run s = .ok (t, s') := by
              simpa only [free, Bool.false_eq_true, ite_false, checkExprAs, indicesOf_var, pure_bind, usePlace,
                Bool.false_eq_true, ite_false] using ok
            rcases locals.access v mem with ⟨-, notR, -⟩ | ⟨-, -, -, type, y, m, sub, alias⟩
            · obtain ⟨access, type⟩ := locals.access.scalar mem (name ▸ opListUses_var avoid) notR
                (name ▸ by simpa [opExpr] using h)
              by_cases owned : v.access = .owned
              · simp only [owned] at ok
                obtain ⟨rfl, init, w, layout, rfl⟩ := transferVar mode found owned t s' ok
                exact ⟨v, rfl, rfl, .var found access type init, setVar_layout found layout, rfl, rfl, rfl⟩
              · obtain ⟨rfl, rfl, init⟩ := checkedVariableAs mode found access type (copied (access.free owned))
                exact ⟨v, rfl, rfl, .var found access type init, rfl, rfl, rfl, rfl⟩
            · obtain ⟨rfl, rfl, init⟩ := Check.RefFacts.checkedAliasVar found alias (copied (by rw [alias]; rfl))
              refine ⟨v, rfl, rfl, .refVar found alias type fun strict w root => ?_, rfl, rfl, rfl, rfl⟩
              obtain ⟨w', root', ready⟩ := (init strict.1 strict.2).2.2 (.var y) (List.mem_singleton_self _)
              simp only [splitPlace] at root' ready
              rw [root] at root'
              cases root'
              exact ready
        · intro err
          refine CheckDoes.never ?_
          cases err <;> exact CheckReads.fail _
      · rintro t mid ⟨v, found, rfl, typed, rest⟩
        exact CheckDoes.ofReads (expectSame .call target _) fun _ s'' eq same => by
          rw [eq]; exact ⟨same ▸ typed, rest⟩
    · intro err
      refine CheckDoes.never ?_
      split
      · exact CheckReads.rejectAfter _ _
      · exact CheckReads.fail _
  | .place (.transferred _) | .list ..
  | .method .. | .temp .. | .withDrops .. | .str _ | .transfer _ | .copy _ | .listInit .. =>
    simp [opExpr, fieldRead] at h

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
  have finish {mid : Check.State} (h : (checkExit prog >>= fun _ =>
      modify (fun s : Check.State => {s with live := false}) : CheckM Unit).run mid = .ok ((), s')) :
      s' = {mid with live := false, changes := s'.changes} := by
    obtain ⟨⟨⟩, mid', exit, last⟩ := bind_ok h
    obtain ⟨eq, -⟩ := exitReads prog mid mid.changes () mid' exit
    cases last
    rw [eq]
  cases value with
  | none =>
    cases none : sig.result == .noneType with
    | false =>
      simp only [none, Bool.false_eq_true, ite_false] at check
      obtain ⟨_, _, h, _⟩ := bind_ok check
      exact nomatch h
    | true =>
      simp only [none, ite_true] at check
      rw [finish check]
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
    rw [finish rest]
    obtain ⟨typed, layout, _, phase, quiet⟩ :=
      checkedReturnValue sig.result mode fragment locals (exprs e rfl) (avoid e rfl) () mid first
    exact ⟨fun strict => RunsStmt.ret (fun e' h => by cases h; exact typed.strict strict) result
        (fun h => nomatch h), (fun h => nomatch h), locals.ofLayout layout.symm, by simp [falls],
      phase, quiet⟩

end MojoGrimoire.Soundness
