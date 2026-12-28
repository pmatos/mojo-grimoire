import MojoGrimoireProofs.Soundness.ViewedLiterals
import MojoGrimoireProofs.Soundness.PendingArgs
import MojoGrimoireProofs.Soundness.RefRoot
import MojoGrimoireProofs.Soundness.Runs
import MojoGrimoireProofs.Soundness.StructRead
import MojoGrimoire.Check.Methods

/-!
A call evaluates arguments from left to right. A scalar variable passed
by value is located during evaluation and read from the store the last
argument leaves. A later argument can change its value to another scalar
of the same type. A mutable argument names the cell of a variable,
directly or through a reference. A read-only struct argument can borrow
a place in a struct cell. A later write preserves its type.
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
    ReadOnly (prepareArg prog env (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      copyResult prm (.place (.var x))) m
      (match prm.conv with
        | .owned => .copy (.loc b.ref)
        | .mutable => .arg (.place b.ref)
        | _ => .load (.loc b.ref)) := by
  have operand := operandVar lookup prog n m
  rcases (scalarParam_parts param).1 with conv | conv | conv
  · have byValue := passedByValue_byValue (prog := prog) param (by simp [conv])
    unfold prepareArg
    simp only [viewsLiteral_plain (scalar_noView param), Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true]
    rw [conv]
    simp only [byValue, ite_true]
    exact operand.bind (ReadOnly.pure _ m)
  · unfold prepareArg
    rw [conv]
    simp only
    exact operand.bind (ReadOnly.pure _ m)
  · have byValue := passedByValue_scalar (prog := prog) param
    rw [conv] at byValue
    unfold prepareArg
    simp only [viewsLiteral_plain (scalar_noView param), Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true]
    rw [conv]
    simp only [byValue]
    exact (readVariableRef lookup prog n m).bind (ReadOnly.pure _ m)

/-- The binding that a frame's environment gives a variable is no mark. -/
theorem ScalarFrameAt.seenNamed {parts building : Bool} {prog : Program} {store : Array Value} {vars : List VarState}
    {env : Env} (frame : ScalarFrameAt parts prog store vars env building) {x : Name} {v : VarState} {b : Binding}
    (found : vars.find? (·.name == x) = some v) (lookup : env.lookup x = some b) : (x, b) ∈ named env := by
  have name : v.name = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
  subst name
  exact frame.bound (List.mem_of_find?_eq_some found) lookup

/-- Evaluating a scalar argument for a scalar parameter, without reading
it, gives an operand or a value of the parameter's type, or the cell of
the variable passed `mut`, and overwrites only scalars in cells of the
variables. -/
theorem prepareArg_scalar {prog : Program} {vars : List VarState} {env : Env} {prm : Param} {a : Expr}
    (param : scalarParam prm = true) (shape : exprShape a = true)
    (typed : ScalarTyped prog vars a prm.ty) (place : prm.conv = .mutable → ∃ x, a = .place (.var x))
    (runs : ScalarRuns prog vars env a prm.ty) (n : Nat) (m : Machine) (calls : SafeCalls prog n)
    (frame : ScalarFrame prog m.store vars env building) :
    Executes (prepareArg prog env (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
      (fun a => match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) prm a) m
      (fun p store => PendingAt prog env store prm p ∧ Overwrites env m.store store ∧
        placeLocs [prm] [p] = (mutNames [a] [prm]).map (cellOf env)) := by
  have run := runs n m calls frame
  have scalarTy := (scalarParam_parts param).2
  have viaResult : Executes (evalResult prog n env a) m
      (fun r store => Returns prm.ty r ∧ Overwrites env m.store store) := run.result
  rcases (scalarParam_parts param).1 with conv | conv | conv
  · have byValue := passedByValue_byValue (prog := prog) param (by simp [conv])
    have names : mutNames [a] [prm] = [] := by simp [mutNames, conv]
    rw [names]
    unfold prepareArg
    simp only [viewsLiteral_plain (scalar_noView param), Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true]
    rw [conv]
    cases a
    case place p =>
      simp only [byValue, ite_true]
      exact run.operand.bind fun o s ⟨h, grown⟩ => Executes.pure ⟨h, grown, rfl⟩
    all_goals first
      | (simp [exprShape] at shape; done)
      | (simp only [Expr.asTransfer, (lateOperand_typed typed env).2.2.1,
           (lateOperand_typed typed env).2.2.2, Bool.false_eq_true, ite_false]
         refine viaResult.bind ?_
         rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
         simp only [byValue, ite_true]
         exact Executes.pure ⟨.inl (hv.scalar scalarTy), grown, rfl⟩)
  · have names : mutNames [a] [prm] = [] := by simp [mutNames, conv]
    rw [names]
    unfold prepareArg
    simp only [viewsLiteral_plain (scalar_noView param), Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true]
    rw [conv]
    cases a
    case place p =>
      exact run.operand.bind fun o s ⟨h, grown⟩ => Executes.pure ⟨h, grown, rfl⟩
    all_goals first
      | (simp [exprShape] at shape; done)
      | (simp only [Expr.asTransfer, (lateOperand_typed typed env).2.2.2, Bool.false_eq_true, ite_false]
         cases n with
         | zero => exact Executes.bind (Executes.out m (fun _ _ => False)) fun _ _ h => h.elim
         | succ k =>
           refine ((runs k m (calls.mono (Nat.le_succ k)) frame).result).bind ?_
           rintro r s ⟨⟨v, rfl, hv⟩, grown⟩
           exact Executes.pure ⟨OperandAt.val hv, grown, rfl⟩)
  · obtain ⟨x, rfl⟩ := place conv
    have byValue := passedByValue_scalar (prog := prog) param
    rw [conv] at byValue
    generalize hty : prm.ty = t at typed
    cases typed with
    | var found access scalar init =>
      have name : _ = x := eq_of_beq (List.find?_some (p := fun v : VarState => v.name == x) found)
      obtain ⟨loc, w, ⟨_, lookup⟩, slot, cell⟩ := frame.lookup (List.mem_of_find?_eq_some found) access scalar
      rw [name] at lookup
      have cell' : cellOf env x = loc := by simp [cellOf, lookup, varBinding]
      have read := prepareVar (prog := prog) (n := n) (m := m) (copyResult := fun a =>
        match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) lookup param
      simp only [conv, varBinding] at read
      refine read.executes.weaken fun _ _ ⟨eq, same⟩ => ?_
      subst eq same
      refine ⟨.inl ⟨conv, rfl, ⟨_, frame.seenNamed found lookup, rfl⟩, w, slot, hty ▸ (cell.full (init trivial)).toScalar scalar⟩,
        Overwrites.refl _ _, ?_⟩
      simp [placeLocs, mutNames, conv, cell']
    | refVar found access scalar init =>
      obtain ⟨b, w, loc, cell, lookup, -, -, at_, slot, root, -, -, value⟩ := frame.refCell found access scalar
      have cell' : cellOf env x = loc := by simp [cellOf, lookup, at_]
      have read := prepareVar (prog := prog) (n := n) (m := m) (copyResult := fun a =>
        match (generalizing := false) n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a) lookup param
      simp only [conv] at read
      refine read.executes.weaken fun _ _ ⟨eq, same⟩ => ?_
      subst eq same
      refine ⟨.inl ⟨conv, by rw [at_], ⟨_, frame.seenNamed found lookup, rfl⟩, cell, by rw [at_]; exact slot,
        hty ▸ value (init trivial w root)⟩, Overwrites.refl _ _, ?_⟩
      simp [placeLocs, mutNames, conv, cell', at_]
    | field _ _ _ notVar => exact absurd rfl (notVar x)

/-- The order of a call's arguments: the first is prepared, without being
read, from the machine `m`, then the temporary of an `Int`'s element is
made, if it is one, and the others, left to right, from the machine it
leaves. -/
theorem argsOrder {prog : Program} {env : Env} {prm : Param} {prms : List Param} {a : Expr}
    {rest : List Expr} {acc : List (Pending × Expr)} {n : Nat} {m : Machine} {P : Pending → Machine → Prop}
    {post : List Pending → Machine → Prop}
    {callee : Name} (setter : setterCallee callee = false) (maker : isCopyMaker callee = false) (notRef : prm.conv ≠ .ref)
    (still : a.moved? = none) (made : a.copied? = none)
    (first : RunsAs (do
      let p ← prepareArg prog env (placeRef prog n env) (evalOperand prog n env) (evalResult prog n env ·)
        (fun a => match (generalizing := false) n with
          | 0 => fail .outOfFuel
          | k + 1 => evalResult prog k env a) prm a
      intElemArg prog env prm a p) m P)
    (later : ∀ p s, P p s → RunsAs (evalArgs prog n env prms rest ((p, a) :: acc) callee) s post) :
    RunsAs (evalArgs prog (n + 1) env (prm :: prms) (a :: rest) acc callee) m post := by
  rw [evalArgs]
  have ref : (prm.conv == .ref) = false := by simpa using notRef
  refine RunsAs.bind (RunsAs.nested 1 ?_) later
  have same : argumentOf prog env a = a := by simp [argumentOf, made]
  unfold prepareCallArg
  simp only [setter, ref, same, ite_self, still, maker, Bool.or_self, Bool.false_and, Bool.false_eq_true, ite_false, bind_pure]
  cases prm.conv == .owned && standsForPack prm.name <;> split
  all_goals first
    | exact first
    | exact first.releasing

/-- Once every argument is evaluated, the evaluated arguments are given
in the order of the arguments, and nothing changes. -/
theorem argsDone {prog : Program} {env : Env} {acc : List (Pending × Expr)} {n : Nat} {m : Machine} {callee : Name}
    {post : List Pending → Machine → Prop} (h : post (acc.reverse.map (·.1)) m) :
    RunsAs (evalArgs prog (n + 1) env [] [] acc callee) m post :=
  (RunsAs.pure h).nested 1

/-- The arguments `args` of a call of `fd`: one for each parameter, each an
expression of its parameter's type that runs at it, a scalar expression
or, for a struct parameter, a construction or a forwarded borrow.
The argument of a `mut`
parameter is a variable that may be changed, and no two of them reach the
same variable. -/
structure ArgsRunAt (prog : Program) (ctx : EvalContext prog) (vars : List VarState) (env : Env) (fd : FunDecl)
    (args : List Expr) : Prop where
  arity : args.length = fd.params.length
  typed : ∀ a prm, (a, prm) ∈ args.zip fd.params → ¬ Forwarded prog vars a prm → ScalarTyped prog vars a prm.ty
  runs : ∀ a prm, (a, prm) ∈ args.zip fd.params → ¬ Forwarded prog vars a prm → TypedRunsAt prog ctx vars env a prm.ty
  places : ∀ a prm, (a, prm) ∈ args.zip fd.params → prm.conv = .mutable → ∃ x, a = .place (.var x)
  exclusive : ((mutNames args fd.params).map (varRoot vars)).Nodup
  changeable : MutChangeable vars args fd.params

abbrev ArgsRun (prog : Program) := ArgsRunAt prog (.scalar prog)

end MojoGrimoire.Soundness
