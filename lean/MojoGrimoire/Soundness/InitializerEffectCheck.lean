import MojoGrimoire.Soundness.InitializerRead
import MojoGrimoire.Soundness.ScalarCheckExpr

/-!
Scalar expressions during construction. A field in an argument,
including an operand of a nested call, needs to be initialized exactly
as a field read directly in an assignment. A mutable argument can name
an ordinary parameter but cannot be a field of the receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

variable {prog : Program} {name : Name} {ps : List Param} {s : Check.State}
  {v : VarState} {e : Expr}

/-- Scalar expressions built from ordinary variables and scalar fields of
the receiver. The grammar uses signatures and field declarations, leaving
definite initialization to validation. -/
inductive InitializerExpr (prog : Program) (name : Name) : Expr → Prop where
  | int (n : Int) : InitializerExpr prog name (.int n)
  | bool (b : Bool) : InitializerExpr prog name (.bool b)
  | var {x} (other : x ≠ "self") : InitializerExpr prog name (.place (.var x))
  | field {p} (read : fieldRead prog [("self", .struct name)] p = true) :
      InitializerExpr prog name (.place p)
  | unary {op a} (arg : InitializerExpr prog name a) : InitializerExpr prog name (.unary op a)
  | binary {op a b} (left : InitializerExpr prog name a) (right : InitializerExpr prog name b) :
      InitializerExpr prog name (.binary op a b)
  | call {f fd args} (other : f ≠ "self") (free : structFree prog f = true)
      (found : findCallee prog f = some fd)
      (fields : ∀ a prm, (a, prm) ∈ args.zip fd.params → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g))
      (each : ∀ a ∈ args, InitializerExpr prog name a) : InitializerExpr prog name (.call f args)

theorem InitializerExpr.operand (h : InitializerExpr prog name e) :
    opExpr prog [("self", .struct name)] e = true := by
  induction h with
  | int | bool => simp [opExpr]
  | var other => simp [opExpr, List.lookup, beq_false_of_ne other]
  | @field p read => cases p <;> first | simpa [opExpr] using read | simp [fieldRead] at read
  | unary _ ih => simpa [opExpr] using ih
  | binary _ _ l r => simp [opExpr, l, r]
  | @call f fd args other free _ _ _ ih =>
    simp only [opExpr, Bool.and_eq_true]
    refine ⟨⟨by simp [List.lookup, beq_false_of_ne other], free⟩, opActuals_of_args ?_ _⟩
    rw [opArgs_eq_all, List.all_eq_true]
    exact fun a mem => opArg_of_expr (ih a mem)

theorem InitializerExpr.noIndex (h : InitializerExpr prog name e) (p : Place) (i : Expr) :
    e ≠ .place (.index p i) := by
  intro eq
  subst e
  cases h with
  | field read => cases read

theorem ReceiverFrame.callVars (frame : ReceiverFrame name ps s v) {args : List Expr} {params : List Param}
    (each : ∀ a ∈ args, InitializerExpr prog name a)
    (fields : ∀ a prm, (a, prm) ∈ args.zip params → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g)) :
    CallVars prog [("self", .struct name)] s.vars args params := by
  refine ⟨?_, frame.origins, .inr (fun a prm mem =>
    ⟨opArg_of_expr (each a (List.of_mem_zip mem).1).operand, fields a prm mem⟩)⟩
  intro w mem
  rw [frame.vars, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
    exact .inl (Check.paramState_notAlias p)
  · exact .inl (by rw [frame.out]; simp)

/-- A name other than the receiver's denotes an ordinary parameter. -/
theorem ReceiverFrame.scalar (frame : ReceiverFrame name ps s v)
    (ordinary : ∀ p ∈ ps, scalarParam p = true ∧ isTempName p.name = false)
    {w : VarState} (mem : w ∈ s.vars) (other : w.name ≠ "self") :
    ScalarAccess w.access ∧ (w.ty = .int ∨ w.ty = .bool) := by
  rw [frame.vars, List.mem_append, List.mem_singleton] at mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (mem.resolve_right (fun eq => other (eq ▸ frame.named)))
  have scalar := (ordinary p (List.mem_reverse.mp hp)).1
  exact ⟨(paramState_scalar scalar).2.2.1, by rw [Check.paramState_ty]; exact (scalarParam_parts scalar).2⟩

/-- A successful check derives the ordinary scalar typing, including
the result and argument types, exclusivity and mutability of every call.
It leaves the receiver and ordinary parameters in place. -/
theorem InitializerExpr.checked (h : InitializerExpr prog name e) (fragment : OpFunctions prog)
    (frame : ReceiverFrame name ps s v)
    (ordinary : ∀ p ∈ ps, scalarParam p = true ∧ isTempName p.name = false) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef e) s (ScalarTypedAs prog (Strict s) s.vars e) := by
  have mode : ScalarMode s := ⟨.inl frame.strict.2, frame.quiet⟩
  induction h generalizing asRef with
  | int i => rw [Check.checkExprAs_int]; exact CheckReads.pure _ (.int i)
  | bool b => rw [Check.checkExprAs_bool]; exact CheckReads.pure _ (.bool b)
  | @var x other =>
    intro c t next ok
    cases found : s.vars.find? (·.name == x) with
    | none => rw [unknownVariable (s := {s with changes := c}) found] at ok; contradiction
    | some w =>
      have named : w.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      obtain ⟨access, scalar⟩ := frame.scalar ordinary (List.mem_of_find?_eq_some found) (by rwa [named])
      obtain ⟨rfl, rfl, init⟩ :=
        checkedVariableAs (s := {s with changes := c}) (mode.changes c) found access scalar ok
      exact ⟨rfl, .var found access scalar init⟩
  | @field p read =>
    obtain ⟨x, t, u, steps, inP, path, typed, scalar, notVar⟩ := fieldRead_parts read
    have named : x = "self" := Classical.byContradiction fun ne => by
      simp [List.lookup, beq_false_of_ne ne] at inP
    subst x
    have ty : t = .struct name := by simpa [List.lookup] using inP.symm
    subst t
    have place : ReceiverField prog name p u :=
      ⟨by rwa [← fieldSteps_path path], notVar, typeOfPath_of_pathTy typed⟩
    apply (frame.read place scalar asRef).weaken
    rintro _ ⟨rfl, filled⟩
    exact .field frame.found (placeRoot_of_fieldSteps path) ⟨.inr ⟨frame.out, filled⟩, name, frame.typed⟩
      notVar (by rw [frame.typed]; exact typed) scalar
  | unary arg ih => exact scalarUnaryReads asRef arg.operand (ih _)
  | binary left right ihl ihr =>
    have noTemps : s.vars.any (isTempName ·.name) = false := by
      rw [List.any_eq_false]
      intro w mem
      rw [frame.vars, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
        rw [Check.paramState_name]
        simp [(ordinary p (List.mem_reverse.mp hp)).2]
      · rw [frame.named, isTempName, String.startsWith_string_iff]
        decide
    exact scalarBinaryReads asRef fragment noTemps left.operand right.operand ihl ihr
  | @call f fd args other free found fields each ih =>
    have callee := fragment.callee free found
    have names : ∀ w ∈ s.vars, w.name = f → (w.ty = .int ∨ w.ty = .bool) ∨ ∃ u, w.ty = .list u :=
      fun w mem eq => .inl (frame.scalar ordinary mem (by rwa [eq])).2
    have sig : callSig prog f = .ok (funSig fd false) := by
      cases found : callSig prog f with
      | error err => exact absurd ((callSig_error callee.free found).symm.trans callee.found) (by simp)
      | ok sig =>
        obtain ⟨fd', selected, rfl⟩ := callSig_ok callee.free found
        cases Option.some.inj (selected.symm.trans callee.found)
        rfl
    have h := InitializerExpr.call other free found fields each
    have actuals := (opArg_call (opArg_of_expr h.operand)).2.1
    rw [Check.checkExprAs_call]
    dsimp only
    split
    all_goals
      apply CheckReads.bind (resolveCalleeReads prog f _ s)
      intro _ _
      try (apply CheckReads.bind (typeFirstReads _ _ _ _ s); intro _ _)
      apply CheckReads.bind (requireInPlaceReads _ _ s)
      intro _ _
      apply CheckReads.bind (rejectCalledVar_unbound prog f _ names)
      intro _ unbound
      rw [sig]
      exact checkedNamedCall mode fragment (frame.callVars each fields) callee unbound actuals
        (opNoElemMut_noElem fun a mem => (each a mem).noIndex) (fun a mem _ => ih a mem) _ _ _ _

end MojoGrimoire.Soundness
