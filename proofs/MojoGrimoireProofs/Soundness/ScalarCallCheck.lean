import MojoGrimoireProofs.Soundness.ScalarCall
import MojoGrimoireProofs.Soundness.ScalarElab
import MojoGrimoireProofs.Soundness.ScalarSimple
import MojoGrimoireProofs.Soundness.ScalarCallOperand
import MojoGrimoireProofs.Soundness.ScalarCheckExpr

/-!
A valid expression statement of the fragment gives its expression a type
and preserves the checker state except for recorded changes. A call also
has its setter and temporary-origin cases checked.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A call to a function of a program of the fragment points into no temporary. -/
theorem tempOrigin_call {prog : Program} {s : Check.State} {f : Name} {args : List Expr}
    (fragment : OpFunctions prog) (ordinary : OrdinaryCallee f) (free : structFree prog f = true)
    (fits : findCallee prog f = none → unfitSig f = none) :
    CheckReads (tempOrigin prog false (.call f args)) s (· = false) := by
  rw [tempOrigin]
  simp only [findVar, bind_assoc]
  apply CheckReads.bind (CheckReads.get s)
  intro st same
  rw [same]
  split
  · rename_i hsig
    obtain ⟨fd, callee, eq⟩ := fragment.signature ordinary free fits hsig
    simp [funSig, callee.origin, Check.resultOut_none callee.noOut] at eq
  · simp only [pure_bind]
    split <;> exact CheckReads.pure s rfl

/-- A call of a function of the fragment returns no reference through a
`var` parameter. -/
theorem deadCall_call {prog : Program} {s : Check.State} {f : Name} {args : List Expr}
    (fragment : OpFunctions prog) (ordinary : OrdinaryCallee f) (free : structFree prog f = true)
    (fits : findCallee prog f = none → unfitSig f = none) :
    CheckReads (Check.deadCall prog (.call f args)) s (· = none) := by
  rw [Check.deadCall]
  simp only [findVar, bind_assoc]
  apply CheckReads.bind (CheckReads.get s)
  intro st same
  rw [same]
  simp only [pure_bind]
  split
  · exact CheckReads.pure s rfl
  · cases hsig : callSig prog f with
    | error _ => exact CheckReads.pure s rfl
    | ok sig =>
      obtain ⟨fd, callee, rfl⟩ := fragment.signature ordinary free fits hsig
      have none := Check.Signature.ownedOrigin_none (sig := funSig fd false) (by
        rw [Check.funSig_origin]; cases fd.resultOut <;> simp [callee.origin])
      exact CheckReads.pure s (by simp [Except.toOption, none])

/-- An ordinary call is no setter of a subscript, which inference makes of
an assignment to one. -/
theorem checkSetter_none {f : Name} (ordinary : OrdinaryCallee f) (prog : Program) (args : List Expr) :
    checkSetter prog (.call f args) = pure () := by
  unfold checkSetter
  split
  · next eq =>
    cases eq
    simp [ordinary.noMethod]
  · rfl

/-- Checking an expression statement that is no place reads the state and
types the expression. -/
theorem checkedScalarExprStmt {prog : Program} {sig : FunDecl} {s : Check.State} {e : Expr}
    {L R : List Name} {P : List (Name × Ty)} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false) (locals : LocalVars L R P s.vars)
    (h : opExpr prog P e = true) (avoid : opListUses prog L R e = true)
    (place : ∀ p, e ≠ .place p) :
    CheckReads (checkSimple prog sig (.expr e)) s
      (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars e t) := by
  have typed := checkedScalarExpr mode fragment noTemps locals h avoid false
  by_cases call : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := call
    rw [Check.checkSimple_expr]
    have ordinary := opArg_ordinary (opArg_of_expr h)
    have fits := opArg_fits (opArg_of_expr h) (opExpr_free h)
    simp only [checkSetter_none ordinary, pure_bind]
    apply CheckReads.bind (deadCall_call (args := args) fragment ordinary (opExpr_free h) fits)
    rintro _ rfl
    apply CheckReads.bind typed
    intro t hty
    apply CheckReads.bind (tempOrigin_call (s := s) fragment ordinary (opExpr_free h) fits)
    rintro _ rfl
    simp only [Bool.false_eq_true, ite_false, ite_true]
    have gate : CheckReads (requireDeinitable prog t "(expression temporary)") s (fun _ => True) := ?_
    · intro log r mid ok
      exact ⟨(gate log r mid ok).1, t, hty⟩
    unfold requireDeinitable
    exact ScalarAssign.endGateReads _ _ s
  cases e <;> first
    | exact (call ⟨_, _, rfl⟩).elim
    | exact absurd rfl (place _)
    | (rw [Check.checkSimple_plainExpr _ _ _ rfl]
       exact CheckReads.bind typed fun t hty => CheckReads.pure s ⟨t, hty⟩)
    | simp [opExpr] at h

/-- Checking a place of fields on a line of its own reaches no element and
so needs no initialized value: only the fields are typed. -/
theorem locateReadsFields (prog : Program) (s : Check.State) (p : Place) (x : Name)
    (steps : List MojoGrimoire.Interp.Step) (path : fieldSteps p = some (x, steps)) :
    CheckReads (locateReads prog p) s (fun _ => True) := by
  match p with
  | .var y =>
    rw [Check.locateReads_var]
    exact CheckReads.pure s trivial
  | .field q f =>
    rw [Check.locateReads_field]
    replace path := fieldSteps_field path
    obtain ⟨⟨y, inner⟩, hq, -⟩ := path
    exact locateReadsFields prog s q y inner hq
  | .index q i => simp [fieldSteps] at path
  | .transferred q => simp [fieldSteps] at path
termination_by structural p

/-- Checking a place on a line of its own that is no element types it and
locates it. It does not require the variable, or the field of one, to be
initialized. -/
theorem checkedPlaceExprStmt {prog : Program} {sig : FunDecl} {s : Check.State} {p : Place}
    {L R : List Name} {P : List (Name × Ty)} (locals : LocalVars L R P s.vars)
    (h : opExpr prog P (.place p) = true) (avoid : opListUses prog L R (.place p) = true)
    (notElem : ∀ q i, p ≠ .index q i) :
    CheckReads (checkSimple prog sig (.expr (.place p))) s
      (fun _ => ∃ t, ScalarTypedAs prog False s.vars (.place p) t) := by
  rw [Check.checkSimple_expr_place]
  cases p with
  | var x =>
    have out := opListUses_var avoid
    have notP : P.lookup x = none := by simpa [opExpr] using h
    have tyReads : CheckReads (Check.placeTy prog (.var x)) s
        (fun _ => ∃ v, s.vars.find? (·.name == x) = some v) := by
      rw [Check.placeTy_var]
      apply CheckReads.bind (lookupFound x s)
      intro v found
      exact CheckReads.pure s ⟨v, found⟩
    rw [ScalarCheck.indicesOf_var, Check.locateReads_var]
    simp only [pure_bind]
    apply CheckReads.bind tyReads
    intro _ ⟨v, found⟩
    have name : v.name = x :=
      eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    have mem := List.mem_of_find?_eq_some found
    rcases locals v mem with ⟨-, notR, -⟩ | ⟨-, -, -, scalar, y, m, sub, alias⟩
    · have scalar := locals.scalar mem (by rw [name]; exact out) notR (by rw [name]; exact notP)
      exact CheckReads.pure s ⟨v.ty, .var found scalar.1 scalar.2 (fun absurd => absurd.elim)⟩
    · exact CheckReads.pure s ⟨v.ty, .refVar found alias.1 scalar (fun absurd => absurd.elim)⟩
  | field q f =>
    have fr : fieldRead prog P (.field q f) = true := by simpa [opExpr] using h
    obtain ⟨x, t, u, steps, inP, path, typed, scalar, notVar⟩ := fieldRead_parts fr
    apply CheckReads.bind (checkIndicesFields prog s path)
    intro _ _
    apply CheckReads.bind (placeTyFound prog s path)
    intro _ ⟨v, found⟩
    refine (locateReadsFields prog s (.field q f) x steps path).weaken ?_
    intro _ _
    have mem := List.mem_of_find?_eq_some found
    have name : v.name = x :=
      eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨ty, ro, S, hS⟩ := locals.struct mem (by rw [name]; exact inP)
    rw [← ty] at typed
    exact ⟨u, .field found (placeRoot_of_fieldSteps path) ⟨.inl (.inl ro), S, hS⟩ notVar typed scalar⟩
  | index q i => exact absurd rfl (notElem q i)
  | transferred q | deref y e => simp [opExpr, fieldRead] at h

/-- Checking an element of a list variable on a line of its own checks its
index and reads the list, which must be initialized where the checker
validates ownership, and types the element. -/
theorem checkedElemExprStmt {prog : Program} {sig : FunDecl} {s : Check.State} {x : Name} {i : Expr}
    {L R : List Name} {P : List (Name × Ty)} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false) (locals : LocalVars L R P s.vars)
    (h : opExpr prog P (.place (.index (.var x) i)) = true)
    (avoid : opListUses prog L R (.place (.index (.var x) i)) = true) :
    CheckReads (checkSimple prog sig (.expr (.place (.index (.var x) i)))) s
      (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars (.place (.index (.var x) i)) t) := by
  simp only [opExpr, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  simp only [opListUses, Bool.and_eq_true, List.contains_iff_mem] at avoid
  have index (ref : Bool) : CheckReads (checkExprAs prog ref i) s
      (ScalarTypedAs prog (Strict s) s.vars i) :=
    checkedScalarExpr (s := s) ⟨mode.phase, mode.quiet⟩ fragment noTemps locals h.2 avoid.2 ref
  rw [Check.checkSimple_expr_place]
  cases found : s.vars.find? (·.name == x) with
  | none =>
    intro c a s' ok
    obtain ⟨_, _, indices, _⟩ := CallInput.bind_success ok
    exact (Check.checkIndices_missing (s := {s with changes := c}) found indices).elim
  | some v =>
    have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
    obtain ⟨access, u, ty, scalar⟩ :=
      locals.list (List.mem_of_find?_eq_some found) (name ▸ avoid.1) (by rw [name]; exact h.1)
    have list : ∀ t es, i ≠ .list t es := fun t es eq => by subst i; simp [opExpr] at h
    have str : ∀ a, i ≠ .str a := fun a eq => by subst i; simp [opExpr] at h
    apply CheckReads.bind (elemIndicesReads mode found ty list str (fun _ h => ScalarCheck.typed_fixed h) index)
    intro _ typed
    have elemTy : CheckReads (Check.placeTy prog (.index (.var x) i)) s (· = u) := by
      intro c t s' ok
      rw [Check.placeTy_elem (s := {s with changes := c}) found ty] at ok
      cases ok
      exact ⟨rfl, rfl⟩
    apply CheckReads.bind elemTy
    intro _ _
    rw [Check.locateReads_index, Check.locateReads_var, ← ScalarCheck.scalarCheckVariableRead]
    simp only [discard, LawfulFunctor.map_const, Function.comp_apply, map_eq_pure_bind, bind_assoc, pure_bind]
    apply CheckReads.bind (listVarReads mode found access)
    intro _ ⟨_, init⟩
    exact CheckReads.pure s ⟨u, .elem found access ty scalar init typed⟩

/-- A checked expression statement keeps the frame and every variable's state. -/
theorem checkedExprStmt {L R : List Name} {P : List (Name × Ty)} {prog sig res s s' e} (mode : ScalarMode s)
    (locals : ScalarVars L R P s.vars) (fragment : OpFunctions prog) (h : opExpr prog P e = true)
    (avoid : opListUses prog L R e = true) (check : (checkSimple prog sig (.expr e)).run s = .ok ((),s')) :
    CheckedScalarStmt prog L R P res (.expr e) s s' := by
  by_cases place : ∃ p, e = .place p
  · obtain ⟨p, rfl⟩ := place
    by_cases elem : ∃ q i, p = .index q i
    · obtain ⟨q, i, rfl⟩ := elem
      obtain ⟨x, rfl⟩ : ∃ x, q = .var x := by
        cases q with
        | var x => exact ⟨x, rfl⟩
        | _ => simp [opExpr, fieldRead] at h
      obtain ⟨same, _, typed⟩ :=
        checkedElemExprStmt mode fragment locals.noTemps locals.access h avoid s.changes () s' check
      rw [same]
      exact .ofScope locals rfl (fun strict => RunsStmt.exprElem (typed.strict strict))
        (ScalarChanges.unchanged _) rfl rfl rfl
    · have notElem : ∀ q i, p ≠ .index q i := fun q i eq => elem ⟨q, i, eq⟩
      obtain ⟨same, _, typed⟩ :=
        checkedPlaceExprStmt locals.access h avoid notElem s.changes () s' check
      rw [same]
      exact .ofScope locals rfl (fun _ => RunsStmt.exprPlace typed notElem)
        (ScalarChanges.unchanged _) rfl rfl rfl
  · obtain ⟨same, _, typed⟩ :=
      checkedScalarExprStmt mode fragment locals.noTemps locals.access h avoid
        (fun p hp => place ⟨p, hp⟩) s.changes () s' check
    rw [same]
    exact .ofScope locals rfl
      (fun strict => RunsStmt.expr (typed.strict strict) h (fun q hq => place ⟨q, hq⟩))
      (ScalarChanges.unchanged _) rfl rfl rfl

end MojoGrimoire.Soundness
