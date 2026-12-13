import MojoGrimoire.Soundness.ScalarArgs

/-!
Scalar arguments passed by value can contain calls and can read their
operands after later arguments have run. Mutable scalar roots are
located directly in the caller's frame.
-/

namespace MojoGrimoire.Soundness

variable {building : Bool}
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A variable passed to a scalar parameter is located, not read: it is
passed as a copy of its cell to a `var` parameter, as a load of its cell
to a `read` one, and as its cell to a `mut` one, and the machine is
unchanged. Its value is read once every argument is evaluated. -/
theorem prepareVar {prog : Program} {env : Env} {x : Name} {b : Binding} {prm : Param} {n : Nat}
    {m : Machine} {copyResult : Expr → EvalM Result} (lookup : env.lookup x = some b)
    (param : scalarParam prm = true) :
    ReadOnly (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      copyResult prm (.place (.var x))) m
      (match prm.conv with
        | .owned => .copy (.loc b.ref)
        | .mutable => .arg (.place b.ref)
        | _ => .load (.loc b.ref)) := by
  have operand := operandVar lookup prog n m
  rcases (scalarParam_parts param).1 with conv | conv | conv
  · have byValue := passedByValue_byValue (prog := prog) param (by simp [conv])
    unfold prepareArg
    rw [conv]
    simp only [byValue, ite_true]
    exact operand.bind (ReadOnly.pure _ m)
  · unfold prepareArg
    rw [conv]
    simp only [ite_true]
    exact operand.bind (ReadOnly.pure _ m)
  · have byValue := passedByValue_scalar (prog := prog) param
    rw [conv] at byValue
    unfold prepareArg
    rw [conv]
    simp only [byValue]
    exact (readVariableRef lookup prog n m).bind (ReadOnly.pure _ m)

/-- Evaluating a scalar argument for a scalar parameter, without reading
it, gives an operand or a value of the parameter's type, and never a place
passed by reference. An expression argument may write permitted fields. -/
theorem prepareArg_value {prog : Program} {policy} {ctx : EvalContext prog} {vars : List VarState} {env : Env} {prm : Param} {a : Expr}
    (param : scalarParam prm = true)
    (typed : ScalarTypedIn policy prog True vars a prm.ty) (copy : prm.conv ≠ .mutable)
    (runs : ScalarRunsAt prog ctx vars env a prm.ty) (n : Nat) (m : Machine) (calls : ctx.ready n)
    (frame : ScalarFrameAt ctx.parts prog m.store vars env building) :
    Executes (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m
      (fun p store => PendingAt prog env store prm p ctx.parts ∧ OverwritesAt ctx.fields env m.store store ∧
        (∀ r, p ≠ .arg (.place r)) ∧
        (∀ b r, p ≠ .arg (.tempBack b r))) := by
  have shape := typed.shape
  have run := runs n m calls frame
  have scalarTy := (scalarParam_parts param).2
  have viaResult : Executes (evalResult prog n env a) m
      (fun r store => Returns prm.ty r ∧ OverwritesAt ctx.fields env m.store store) := run.result
  rcases (scalarParam_parts param).1 with conv | conv | conv
  · have byValue := passedByValue_byValue (prog := prog) param (by simp [conv])
    unfold prepareArg
    rw [conv]
    cases a
    case place p =>
      simp only [byValue, ite_true]
      exact run.operand.bind fun o s ⟨h, grown⟩ => Executes.pure ⟨h, grown, by rintro r ⟨⟩, by rintro b r ⟨⟩⟩
    all_goals first
      | (simp [exprShape] at shape; done)
      | (simp only [lateCall_typed typed]
         refine viaResult.bind ?_
         rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
         simp only [byValue, ite_true]
         exact Executes.pure ⟨hv.scalar scalarTy, grown, by rintro r ⟨⟩, by rintro b r ⟨⟩⟩)
  · unfold prepareArg
    rw [conv]
    cases a
    case place p =>
      simp only [ite_true]
      exact run.operand.bind fun o s ⟨h, grown⟩ => Executes.pure ⟨h, grown, by rintro r ⟨⟩, by rintro b r ⟨⟩⟩
    all_goals first
      | (simp [exprShape] at shape; done)
      | (simp only [lateCall_typed typed, Option.isSome_none, Bool.false_eq_true, ite_false]
         cases n with
         | zero => exact Executes.bind (Executes.out m (fun _ _ => False)) fun _ _ h => h.elim
         | succ k =>
           refine ((runs k m (ctx.mono calls (Nat.le_succ k)) frame).result).bind ?_
           rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
           exact Executes.pure ⟨OperandAt.val hv, grown, by rintro r ⟨⟩, by rintro b r ⟨⟩⟩)
  · exact absurd conv copy

/-- Evaluating a scalar argument for a scalar parameter, without reading
it, gives an operand or a value of the parameter's type, or the cell of
the variable passed `mut`, and overwrites only scalars in cells of the
variables. -/
theorem prepareArg_scalar {prog : Program} {vars : List VarState} {env : Env} {prm : Param} {a : Expr}
    (param : scalarParam prm = true)
    (typed : ScalarTyped prog vars a prm.ty) (place : prm.conv = .mutable → ∃ x, a = .place (.var x))
    (runs : ScalarRuns prog vars env a prm.ty) (n : Nat) (m : Machine) (calls : SafeCalls prog n)
    (frame : ScalarFrame prog m.store vars env building) :
    Executes (prepareArg prog (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m
      (fun p store => PendingAt prog env store prm p ∧ Overwrites env m.store store ∧
        placeLocs [prm] [p] = (mutNames [a] [prm]).map (cellOf env) ∧
        (∀ b r, p ≠ .arg (.tempBack b r))) := by
  by_cases conv : prm.conv = .mutable
  · obtain ⟨x, rfl⟩ := place conv
    generalize hty : prm.ty = t at typed
    cases typed with
    | var found access scalar init =>
      have name : _ = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      obtain ⟨loc, w, lookup, slot, cell⟩ := frame.lookup (List.mem_of_find?_eq_some found) access scalar
      rw [name] at lookup
      have cell' : cellOf env x = loc := by simp [cellOf, lookup, varBinding]
      have read := prepareVar (prog := prog) (n := n) (m := m) (copyResult := fun a =>
        match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) lookup param
      simp only [conv, varBinding] at read
      refine read.executes.weaken fun _ _ ⟨eq, same⟩ => ?_
      subst eq same
      refine ⟨.inl ⟨conv, rfl, ⟨_, lookup_mem lookup, rfl⟩, w, slot, hty ▸ (cell.full (init trivial)).toScalar scalar⟩,
        Overwrites.refl _ _, ?_, by rintro b r ⟨⟩⟩
      simp [placeLocs, mutNames, conv, cell']
    | refVar found access scalar init =>
      obtain ⟨b, w, loc, cell, lookup, -, at_, slot, root, value⟩ := frame.refCell found access scalar
      have cell' : cellOf env x = loc := by simp [cellOf, lookup, at_]
      have read := prepareVar (prog := prog) (n := n) (m := m) (copyResult := fun a =>
        match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) lookup param
      simp only [conv] at read
      refine read.executes.weaken fun _ _ ⟨eq, same⟩ => ?_
      subst eq same
      refine ⟨.inl ⟨conv, by rw [at_], ⟨_, lookup_mem lookup, rfl⟩, cell, by rw [at_]; exact slot,
        hty ▸ value (init trivial w root)⟩, Overwrites.refl _ _, ?_, by rintro b r ⟨⟩⟩
      simp [placeLocs, mutNames, conv, cell', at_]
    | field _ _ _ notVar => exact absurd rfl (notVar x)

  · exact (prepareArg_value param typed conv runs n m calls frame).weaken
      fun p _ ⟨held, effect, _, noBack⟩ =>
        ⟨held, effect, by rcases p with (_ | _ | _ | _) | _ | _ | _ | _ | _ <;> simp [placeLocs, mutNames, conv], noBack⟩

end MojoGrimoire.Soundness
