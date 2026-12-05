import MojoGrimoire.Soundness.ScalarSimple
import MojoGrimoire.Soundness.ScalarScopeCheck
import MojoGrimoire.Soundness.ScalarReturn

/-!
Checking a `return` in a scalar body. Its value has the body's result
type, and a bare `return` is allowed only in a body whose result type is
`None`. Returning an owned variable moves its value out, which changes
only that variable's initialization. Nothing after the `return` is
reachable.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check
open ScalarStmtCheck ScalarCheck

/-- Every successful run of the check `x` from the state `s` gives a result
and a state that satisfy `Q`. -/
def CheckDoes {α : Type} (x : CheckM α) (s : Check.State) (Q : α → Check.State → Prop) : Prop :=
  ∀ a s', x.run s = .ok (a, s') → Q a s'

namespace CheckDoes

/-- A check that only reads satisfies what it gives at the state it starts from. -/
theorem ofReads {α : Type} {x : CheckM α} {s} {P : α → Prop} {Q : α → Check.State → Prop}
    (h : CheckReads x s P) (k : ∀ a, P a → Q a s) : CheckDoes x s Q := by
  intro a s' ok
  obtain ⟨rfl, p⟩ := h a s' ok
  exact k a p

/-- Two checks in sequence satisfy what the second gives from every result
and state of the first. -/
theorem bind {α β : Type} {x : CheckM α} {f : α → CheckM β} {s} {Q R}
    (h : CheckDoes x s Q) (k : ∀ a mid, Q a mid → CheckDoes (f a) mid R) :
    CheckDoes (x >>= f) s R := by
  intro b s' ok
  obtain ⟨a, mid, first, rest⟩ := bind_ok ok
  exact k a mid (h a mid first) b s' rest

/-- A check with a handler for its errors satisfies what both the check and
every run of the handler from the starting state give. -/
theorem catchAll {α : Type} {x : CheckM α} {s} {handler : CheckError → CheckM α} {Q}
    (h : CheckDoes x s Q) (k : ∀ e, CheckDoes (handler e) s Q) :
    CheckDoes (tryCatch x handler) s Q := by
  intro a s' ok
  change Except.tryCatch (x s) (fun e => handler e s) = _ at ok
  cases hx : x s with
  | ok pair => rw [hx, Except.tryCatch] at ok; cases ok; exact h _ _ hx
  | error e => apply k e _ _; simpa [hx, Except.tryCatch, StateT.run] using ok

/-- A check that never succeeds satisfies every postcondition. -/
theorem never {α : Type} {x : CheckM α} {s} {Q : α → Check.State → Prop}
    (h : CheckReads x s (fun _ => False)) : CheckDoes x s Q :=
  ofReads h fun _ f => f.elim

end CheckDoes

/-- A loop whose body only reads leaves the state unchanged. -/
theorem CheckReads.forIn_unit {α : Type} {s : Check.State} (xs : List α)
    (f : α → PUnit → CheckM (ForInStep PUnit))
    (h : ∀ x ∈ xs, CheckReads (f x PUnit.unit) s (fun _ => True)) :
    CheckReads (forIn xs PUnit.unit f) s (fun _ => True) := by
  induction xs with
  | nil => exact CheckReads.pure _ trivial
  | cons x rest ih =>
    rw [List.forIn_cons]
    apply CheckReads.bind (h x (.head _))
    intro step _
    cases step with
    | done => exact CheckReads.pure _ trivial
    | yield b => exact ih (fun y mem => h y (.tail _ mem))

/-- The check of the state at a `return` only reads it. -/
theorem exitReads (prog : Program) (s : Check.State) :
    CheckReads (checkExit prog) s (fun _ => True) := by
  unfold checkExit flowCheck flowCheckAt
  apply CheckReads.bind (CheckReads.get s)
  rintro st rfl
  split
  · apply CheckReads.bind (CheckReads.get _)
    rintro st rfl
    apply CheckReads.bind (CheckReads.forIn_unit _ _ fun v _ => ?_)
    · intro _ _
      apply CheckReads.bind (CheckReads.forIn_unit _ _ fun v _ => ?_) fun _ _ => CheckReads.pure _ trivial
      repeat' split
      all_goals first
        | exact CheckReads.pure (post := fun _ => True) _ trivial
        | exact CheckReads.bind (endReads prog _ v) fun _ _ => CheckReads.pure (post := fun _ => True) _ trivial
    · dsimp only
      split
      · exact CheckReads.fail _
      · split
        · exact CheckReads.fail _
        · exact CheckReads.pure _ trivial
  · exact CheckReads.pure _ trivial

/-- A successful read of an owned scalar variable gives its type and keeps
the state. Where the checker validates ownership, it is initialized. -/
theorem readPlaceAs {prog : Program} {s s' : Check.State} {x : Name} {v : VarState} {t : Ty}
    (mode : ScalarMode s) (found : s.vars.find? (·.name == x) = some v) (owned : v.access = .owned)
    (ok : (readPlace prog (.var x)).run s = .ok (t, s')) :
    t = v.ty ∧ s' = s ∧ (Strict s → initialized v.uninit [] = true) := by
  by_cases strict : Strict s
  · cases valid : initialized v.uninit [] && !(v.moved ++ v.pieces).any ([].isPrefixOf ·) with
    | false =>
      rw [readPlace_unreadable found owned strict.2 strict.1 valid] at ok
      contradiction
    | true =>
      rw [readPlace_owned found owned valid] at ok
      cases ok
      exact ⟨rfl, rfl, fun _ => (Bool.and_eq_true_iff.mp valid).1⟩
  · rw [readPlace_loose found owned mode strict] at ok
    cases ok
    exact ⟨rfl, rfl, fun h => absurd h strict⟩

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
  obtain ⟨rfl, same, init⟩ := readPlaceAs mode found owned read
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

/-- A retry after a failed copy check rejects in every case. -/
theorem copyLastDoes {α : Type} {x : CheckM α} {s : Check.State} {Q}
    (h : CheckDoes x s Q) : CheckDoes (copyLast x) s Q := by
  unfold copyLast
  refine CheckDoes.catchAll h fun err => CheckDoes.never ?_
  cases err <;> try exact CheckReads.fail _
  rename_i t
  change CheckReads (do
    modify ({ · with copyChecks := false })
    discard x
    throw (CheckError.implicitCopy t)) s _
  have reset : (modify ({ · with copyChecks := false }) : CheckM Unit).run s =
      .ok ((), {s with copyChecks := false}) := rfl
  intro a s' ok
  rw [ScalarCheck.bindOk _ reset] at ok
  change ((discard x : CheckM Unit) {s with copyChecks := false}).bind _ = _ at ok
  cases hx : (discard x : CheckM Unit) {s with copyChecks := false} with
  | error e => simp [hx, Except.bind] at ok
  | ok pair => rw [hx] at ok; cases pair; contradiction

/-- The facts that checking the value of a `return` gives: the value has
the result type, and the frame keeps its layout and the checker its mode. -/
def ReturnChecked (s : Check.State) (e : Expr) (target : Ty) (s' : Check.State) : Prop :=
  ScalarTypedAs (Strict s) s.vars e target ∧ s'.vars.map scalarLayout = s.vars.map scalarLayout ∧
    s'.live = s.live ∧ s'.phase = s.phase ∧ s'.allChecks = s.allChecks

/-- Checking the value of `return e` for a scalar `e` derives it at the
result type. An owned variable is moved out, and any other value is read. -/
theorem checkedReturnValue {prog : Program} {s : Check.State} {e : Expr} (target : Ty)
    (mode : ScalarMode s) (locals : ScalarVars s.vars) (scalar : scalarExpr e = true) :
    CheckDoes (checkInitValue prog target e (checkReturnValue prog e)) s
      (fun _ s' => ReturnChecked s e target s') := by
  have plain (h : checkReturnValue prog e = checkExpr prog e) :
      CheckDoes (checkInitValue prog target e (checkReturnValue prog e)) s
        (fun _ s' => ReturnChecked s e target s') := by
    rw [h]
    exact CheckDoes.ofReads (checkedScalarInitValue target mode locals.noTemps locals.owned scalar)
      fun _ typed => ⟨typed, rfl, rfl, rfl, rfl⟩
  match e with
  | .int _ | .bool _ | .unary .. | .binary .. => exact plain rfl
  | .place (.var x) =>
    change CheckDoes (typedFirst (valueOwn prog (.place (.var x))) (copyLast (resultCopyLast
      (.place (.var x)) .call target fun r =>
        if r then checkExprAs prog true (.place (.var x)) else checkReturnValue prog (.place (.var x))))) s _
    refine CheckDoes.catchAll ?_ ?_
    · refine copyLastDoes ?_
      unfold resultCopyLast
      refine CheckDoes.bind (Q := fun t s' => ∃ v, s.vars.find? (·.name == x) = some v ∧ t = v.ty ∧
        (Strict s → initialized v.uninit [] = true) ∧ ReturnChecked s (.place (.var x)) v.ty s') ?_ ?_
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
            obtain ⟨owned, type⟩ := locals.owned v mem
            rw [bindOk _ (lookup_found found)] at ok
            simp only [owned] at ok
            obtain ⟨rfl, init, w, layout, rfl⟩ := transferVar mode found owned t s' ok
            exact ⟨v, rfl, rfl, init, .var found type init, setVar_layout found layout, rfl, rfl, rfl⟩
        · intro err
          refine CheckDoes.never ?_
          cases err <;> exact CheckReads.fail _
      · rintro t mid ⟨v, found, rfl, init, typed, rest⟩
        obtain ⟨_, type⟩ := locals.owned v (List.mem_of_find?_eq_some found)
        exact CheckDoes.ofReads (expectScalar target type .call) fun _ same =>
          ⟨same ▸ typed, rest⟩
    · intro err
      refine CheckDoes.never ?_
      split
      · exact CheckReads.rejectAfter _ _
      · exact CheckReads.fail _
  | .place (.field ..) | .place (.index ..) | .place (.transferred _) | .list .. | .call .. | .method ..
  | .temp .. | .withDrops .. | .str _ | .transfer _ | .copy _ | .listInit .. =>
    simp [scalarExpr] at scalar

/-- A checked `return` in a body with no origin and no parameters gives
back a value of the body's result type, and nothing after it is reachable. -/
theorem checkedRetStmt {prog : Program} {sig : FunDecl} {s s' : Check.State} {value : Option Expr}
    (mode : ScalarMode s) (locals : ScalarVars s.vars)
    (origin : sig.origin = none) (params : sig.params = [])
    (scalar : ∀ e, value = some e → scalarExpr e = true)
    (check : (checkSimple prog sig (.ret value)).run s = .ok ((), s')) :
    CheckedScalarStmt prog sig.result (.ret value) s s' := by
  unfold checkSimple at check
  dsimp only at check
  have finish {mid : Check.State} (h : (checkExit prog >>= fun _ =>
      modify (fun s : Check.State => {s with live := false}) : CheckM Unit).run mid = .ok ((), s')) :
      s' = {mid with live := false} := by
    obtain ⟨⟨⟩, mid', exit, last⟩ := bind_ok h
    obtain ⟨rfl, -⟩ := exitReads prog mid () mid' exit
    cases last
    rfl
  cases value with
  | none =>
    cases none : sig.result == .noneType with
    | false =>
      simp only [none, Bool.false_eq_true, ite_false] at check
      obtain ⟨_, _, h, _⟩ := bind_ok check
      exact nomatch h
    | true =>
      simp only [none, ite_true] at check
      obtain rfl := finish check
      exact ⟨fun _ => RunsStmt.ret (fun _ h => nomatch h) (fun _ => eq_of_beq none),
        (fun h => nomatch h), locals, by simp [falls], rfl, rfl⟩
  | some e =>
    simp only [origin, params, List.head?_nil, Option.any_none, Bool.false_eq_true, ite_false,
      ite_self] at check
    obtain ⟨⟨⟩, mid, first, rest⟩ := bind_ok check
    obtain rfl := finish rest
    obtain ⟨typed, layout, _, phase, quiet⟩ :=
      checkedReturnValue sig.result mode locals (scalar e rfl) () mid first
    exact ⟨fun strict => RunsStmt.ret (fun e' h => by cases h; exact typed.strict strict)
        (fun h => nomatch h), (fun h => nomatch h), locals.ofLayout layout.symm, by simp [falls],
      phase, quiet⟩

end MojoGrimoire.Soundness
