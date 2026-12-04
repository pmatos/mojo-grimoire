import MojoGrimoire.Check.Stmt

/-!
What `checkSimple` does, case by case. Proofs about statements use these
lemmas instead of unfolding `checkSimple`, so that a change to how it is
written, which keeps what it does, only has to prove them again here.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core

/-- A run of `x >>= f` that succeeds runs `x` with success, then `f` from the
state that `x` left. -/
theorem run_bind_ok {α β : Type} {x : CheckM α} {f : α → CheckM β} {s s' : State} {b : β}
    (ok : (x >>= f).run s = .ok (b, s')) :
    ∃ a mid, x.run s = .ok (a, mid) ∧ (f a).run mid = .ok (b, s') := by
  change (x s).bind _ = _ at ok
  cases h : x s with
  | error err => simp [h, Except.bind] at ok
  | ok pair =>
    obtain ⟨a, mid⟩ := pair
    exact ⟨a, mid, h, by simpa [h, Except.bind, StateT.run] using ok⟩

/-- A check that ends by throwing never succeeds, even when the error is of
the type phase and `typedFirst` runs `pre` first. -/
theorem typedFirst_throw {α : Type} (pre : CheckM Unit) (err : CheckError) (s s' : State) (a : α) :
    (typedFirst pre (throw err)).run s ≠ .ok (a, s') := by
  intro ok
  change (tryCatch (throw err) _ : CheckM α) s = _ at ok
  change (fun e => (if e.phase == .type then rejectAfter pre e else throw e) s) err = _ at ok
  dsimp only at ok
  split at ok
  · change (inTypePhase pre s).bind _ = _ at ok
    cases h : inTypePhase pre s with
    | error e => simp [h, Except.bind] at ok
    | ok pair => simp [h, Except.bind] at ok; cases ok
  · cases ok

/-- A declaration of a name that no variable in scope has, of a type that
hides no name and may be declared, checks its initializer, if any, at the
declared type, then adds the variable: initialized when it has an
initializer, and uninitialized otherwise. -/
theorem checkSimple_decl_ok {prog : Program} {sig : FunDecl} {x : Name} {t : Ty}
    {init : Option Expr} {s s' : State}
    (visible : t.hidden = none) (declarable : declarableTy prog t = true)
    (ok : (checkSimple prog sig (.decl x t init)).run s = .ok ((), s')) :
    (∀ v ∈ s.vars, v.name ≠ x) ∧ ∃ mid,
      (init = none → mid = s) ∧
      (∀ e, init = some e → (checkInitValue prog t e (checkExpr prog e)).run s = .ok ((), mid)) ∧
      s' = {mid with vars := ⟨x, t, .owned, if init.isSome then [] else [[]], [],
        if init.isSome then [[]] else [], [], []⟩ :: mid.vars} := by
  unfold checkSimple at ok
  dsimp only at ok
  obtain ⟨u, mid, input, rest⟩ := run_bind_ok ok
  unfold checkDeclInput rejectHidden at input
  simp only [visible, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure_bind] at input
  have get : (MonadState.get : CheckM State).run s = .ok (s, s) := rfl
  obtain ⟨_, _, got, input⟩ := run_bind_ok input
  rw [get] at got
  cases got
  cases present : s.vars.any (·.name == x) with
  | true =>
    simp only [present, ↓reduceIte] at input
    obtain ⟨a, mid', dup, _⟩ := run_bind_ok input
    exact False.elim (typedFirst_throw _ _ _ _ _ dup)
  | false =>
    have fresh : ∀ v ∈ s.vars, v.name ≠ x := fun v mem eq =>
      (List.any_eq_false.mp present v mem) (by simp [eq])
    simp only [present, Bool.false_eq_true, ↓reduceIte, declarable] at input
    refine ⟨fresh, mid, ?_, ?_, ?_⟩
    · rintro rfl
      cases input
      rfl
    · rintro e rfl
      exact input
    · cases rest
      rfl

/-- An assignment to a variable, of a value that is not a literal of
unknown element type and not a literal that fits no `Int`: what the
statement checks, in order, with the checks that only other places or
other values need left out. -/
theorem checkSimple_assign_var (prog : Program) (sig : FunDecl) (x : Name) (e : Expr)
    (notList : ∀ es, e ≠ .list .unknown es) (wrong : wrongIntLiteral e = none) :
    checkSimple prog sig (.assign (.var x) e) = (do
      if builtinName prog x then
        if (← findVar x).isNone then throw (CheckError.immutablePlace (.var x))
      let value := checkExprAs prog false e false (some (.var x))
      rejectSetterOnly prog (.var x)
      if let some g ← valueSubscript prog (.var x) then
        return ← assignGetter prog (.var x) g fun t => checkInitValue prog t e value
      let _ ← mark
      let before := (← get).interior
      checkIndices prog (.var x)
      unless ← throughGetter prog (.var x) do let _ ← placeTy prog (.var x)
      requireMutable (.var x)
      typedFirst (valueOwn prog e) <| copyLast do
        let t ← tryCatch value fun err => do
          if err matches .implicitCopy _ && e matches .call .. | .method .. then
            expect (← placeTy prog (.var x)) (← tryCatch (checkExprAs prog true e) fun _ => throw err)
          throw err
        expect (← placeTy prog (.var x)) t
      checkConstructed prog (.var x) e
      changePlace prog (.var x)
      let (x, path) := splitPlace (.var x)
      let v ← lookup x
      if splitPlace.indexed (.var x) || v.access matches .alias .. then
        let s ← get
        set { s with interior := before }
        let _ ← readPlace prog (.var x)
        set s
        return
      checkPartEnd prog v path
      let uninit := initPart prog v.uninit v.ty path
      let outside (us : List Path) := us.filter (!path.isPrefixOf ·)
      let pieces := union (outside v.pieces) ((above path v.uninit).flatMap (piecesTo · path))
      let whole := v.access == .constructing && !v.moved.contains [] && uninit.isEmpty
      setVar { v with uninit, moved := outside v.moved, held := uninitialize v.held path,
                      touched := union (outside v.touched) (above path v.held),
                      pieces := if whole then pieces.filter (!·.isEmpty) else pieces }) := by
  unfold checkSimple
  simp only [wrong, Option.isSome_none, Bool.or_false, plainIndices, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  cases e with
  | list t es =>
    cases t <;> first | rfl | exact absurd rfl (notList es)
  | binary op lhs r => cases lhs <;> rfl
  | _ => rfl

/-- A `print` checks that no variable in scope is named `print`, then each
argument in order, while typing every argument first; then it checks the
places and literals again, and the loads through getters. -/
theorem checkSimple_print (prog : Program) (sig : FunDecl) (args : List Expr) :
    checkSimple prog sig (.print args) = (do
      rejectCalledVar prog "print" (typeArgs prog args)
      let ks ← typedFirst (args.forM (argOwn prog))
        (args.attach.mapM fun ⟨e, _⟩ => do checkPrintArg prog e; mark)
      recheckPlaces prog args ks
      recheckLiterals prog args ks
      let _ ← finishGetterLoads prog args .getters .noneType) := rfl

end MojoGrimoire.Check
