import MojoGrimoire.Soundness.ScalarCall
import MojoGrimoire.Soundness.ScalarElab
import MojoGrimoire.Soundness.ScalarSimple
import MojoGrimoire.Soundness.ScalarCallOperand
import MojoGrimoire.Soundness.ScalarCheckExpr

/-!
A valid expression statement of the fragment gives its expression a type
and preserves the checker state except for recorded changes. A call also
has its setter and temporary-origin cases checked.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- A call to a function of a program of the fragment points into no temporary. -/
theorem tempOrigin_call {prog : Program} {s : Check.State} {f : Name} {args : List Expr}
    (fragment : OpFunctions prog) (free : structFree prog f = true) :
    CheckReads (tempOrigin prog false (.call f args)) s (· = false) := by
  rw [tempOrigin]
  simp only [findVar, bind_assoc]
  apply CheckReads.bind (CheckReads.get s)
  intro st same
  rw [same]
  split
  · rename_i hsig
    obtain ⟨fd, callee, eq⟩ := fragment.signature free hsig
    simp [funSig, callee.origin, Check.resultOut_none callee.noOut] at eq
  · simp only [pure_bind]
    split <;> exact CheckReads.pure s rfl

/-- Checking a call statement as the setter of a subscript, which
inference makes of an assignment to one, restores the state. -/
theorem checkSetterReads (prog : Program) (e : Expr) (s : Check.State) :
    CheckReads (checkSetter prog e) s (fun _ => True) := by
  unfold checkSetter
  repeat' first
    | exact CheckReads.pure _ trivial
    | (apply CheckReads.bindGet; intro _; exact setBack _ _ _)
    | split

/-- Checking an expression statement reads the state and types the expression. -/
theorem checkedScalarExprStmt {prog : Program} {sig : FunDecl} {s : Check.State} {e : Expr}
    {L : List Name} {P : List (Name × Ty)} (mode : ScalarMode s) (fragment : OpFunctions prog)
    (noTemps : s.vars.any (isTempName ·.name) = false) (locals : LocalVars L P s.vars)
    (h : opExpr prog P e = true) (avoid : avoids prog L e = true)
    (place : ∀ p, e ≠ .place p) :
    CheckReads (checkSimple prog sig (.expr e)) s
      (fun _ => ∃ t, ScalarTypedAs prog (Strict s) s.vars e t) := by
  have typed := checkedScalarExpr mode fragment noTemps locals h avoid false
  by_cases call : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := call
    rw [Check.checkSimple_expr]
    apply CheckReads.bind (checkSetterReads prog _ s)
    intro _ _
    apply CheckReads.bind typed
    intro t hty
    apply CheckReads.bind (tempOrigin_call (s := s) fragment (opExpr_free h))
    rintro _ rfl
    exact CheckReads.pure s ⟨t, hty⟩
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
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨y, inner⟩, hq, -⟩ := path
    exact locateReadsFields prog s q y inner hq
  | .index q i => simp [fieldSteps] at path
  | .transferred q => simp [fieldSteps] at path
termination_by structural p

/-- Checking a place on a line of its own types it and locates it. It does
not require a bare variable or a field of one to be initialized, but an
element reads the value it indexes. -/
theorem checkedPlaceExprStmt {prog : Program} {sig : FunDecl} {s s' : Check.State} {p : Place}
    {L : List Name} {P : List (Name × Ty)} (locals : LocalVars L P s.vars)
    (h : opExpr prog P (.place p) = true) (avoid : avoids prog L (.place p) = true)
    (check : (checkSimple prog sig (.expr (.place p))).run s = .ok ((), s')) :
    CheckReads (checkSimple prog sig (.expr (.place p))) s
      (fun _ => ∃ t, ScalarTypedAs prog False s.vars (.place p) t) := by
  rw [Check.checkSimple_expr_place]
  cases p with
  | var x =>
    have out : x ∉ L := by simpa [avoids] using avoid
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
    exact CheckReads.pure s ⟨v.ty, .var found
      (locals.scalar (List.mem_of_find?_eq_some found) (by rw [name]; exact out)
        (by rw [name]; exact notP)).2
      (fun absurd => absurd.elim)⟩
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
    exact ⟨u, .field found (placeRoot_of_fieldSteps path) ⟨ro, S, hS⟩ notVar typed scalar⟩
  | index q i => simp [opExpr, fieldRead] at h
  | transferred q => simp [opExpr, fieldRead] at h

/-- A checked expression statement keeps the frame and every variable's state. -/
theorem checkedExprStmt {L : List Name} {P : List (Name × Ty)} {prog sig res s s' e} (mode : ScalarMode s)
    (locals : ScalarVars L P s.vars) (fragment : OpFunctions prog) (h : opExpr prog P e = true)
    (avoid : avoids prog L e = true) (check : (checkSimple prog sig (.expr e)).run s = .ok ((),s')) :
    CheckedScalarStmt prog L P res (.expr e) s s' := by
  by_cases place : ∃ p, e = .place p
  · obtain ⟨p, rfl⟩ := place
    obtain ⟨same, typed⟩ :=
      (checkedPlaceExprStmt locals.access h avoid check) s.changes () s' check
    obtain ⟨t, typed⟩ := typed
    rw [same]
    exact .ofScope locals rfl (fun _ => RunsStmt.exprPlace typed)
      (ScalarChanges.unchanged _) rfl rfl rfl
  · obtain ⟨same, _, typed⟩ :=
      checkedScalarExprStmt mode fragment locals.noTemps locals.access h avoid
        (fun p hp => place ⟨p, hp⟩) s.changes () s' check
    rw [same]
    exact .ofScope locals rfl
      (fun strict => RunsStmt.expr (typed.strict strict) h (fun q hq => place ⟨q, hq⟩))
      (ScalarChanges.unchanged _) rfl rfl rfl

end MojoGrimoire.Soundness
