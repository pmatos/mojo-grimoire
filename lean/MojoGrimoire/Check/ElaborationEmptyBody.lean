import MojoGrimoire.Check.ElaborationFunctionExit
import MojoGrimoire.Check.EnvCases

/-!
Changing the declaration environment and making parameter lifetimes explicit
preserve the actual checked result for an empty ordinary function or method.
A successful result without a missing return supplies the convention and
reference-origin facts required to transport it across the two programs.
-/

namespace MojoGrimoire.Check.FunctionExitPreservation

open MojoGrimoire.Core MojoGrimoire.Elab

/-- Checking an empty value-returning body with ordinary parameters depends
on its signature and return type. The value report includes missing returns. -/
theorem empty_verdict (p : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool)
    (owner : Option (Option Name)) (resolved : List Name) (empty : fd.body = []) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out)
    (noOrigin : fd.origin = none) :
  checkBody p mode ph stage fd folds owner resolved = (do
    checkSignature p fd
    pure (if fd.result == .noneType then none else some (.missingReturn fd.name), [])) := by
  let start : State := { vars := fd.params.reverse.map paramState, live := true, stale := [], changes := [], phase := ph, stage := stage, folds := folds, resolved }
  have allComplete : EndState start := by
    intro v h
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp h
    exact param_complete a (ordinary _ (List.mem_reverse.mp ma))
  have ex := complete_exit p start allComplete
  dsimp only [start] at ex
  have bs := bodyStates_of_no_out fd ordinary
  simp only [checkBody,bs,checkOrigin,noOrigin,empty,checkBlock,pure_bind,StateT.run_bind,StateT.run_get,
    exitOutside_nil]
  by_cases h : fd.result == Ty.noneType
  · simp only [List.map_reverse] at ex
    cases checkSignature p fd <;> simp [h,ex,bne] <;> rfl
  · simp [h,bne,StateT.run_pure]

theorem validTy_names (p q : Program) (names : p.structs.map StructDecl.name = q.structs.map StructDecl.name) (t : Ty) :
    validTy p t = validTy q t := by
  induction t with
  | struct n =>
    have named (r : Program) : (findStruct r n).isSome = (r.structs.map StructDecl.name).contains n := by
      apply Bool.eq_iff_iff.mpr
      simp [findStruct,List.isSome_find?]
    simp only [validTy,named,names]
  | list _ ih | array _ _ ih => exact ih
  | _ => rfl

/-- Two programs that declare the same structs walk the parameters of a
member alike. -/
theorem memberParams_names (p q : Program)
    (names : p.structs.map StructDecl.name = q.structs.map StructDecl.name)
    (s fn : Name) (deinitSelf : Bool) (seen : List Name) (qs : List Param) :
    memberParams p s fn deinitSelf seen qs = memberParams q s fn deinitSelf seen qs := by
  induction qs generalizing seen with
  | nil => rfl
  | cons a as ih => simp only [memberParams, validTy_names p q names, typeError_names p q names, ih]

/-- Direct rechecking of a lowered ordinary function in the lowered
program gives exactly the original result, including its missing return. -/
theorem checkBody_empty_elabProgram (p : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool)
    (owner : Option (Option Name)) (empty : fd.body = []) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out)
    (noOrigin : fd.origin = none) (phase : ph ≠ .inst) :
    checkBody (elabProgram p) mode ph stage (elabFun p fd) folds owner = checkBody p mode ph stage fd folds owner := by
  rw [checked_empty p (elabProgram p) fd mode ph stage folds owner _ empty ordinary (sameFields_elabProgram p) phase,
    empty_verdict (elabProgram p) fd mode ph stage folds owner _ empty ordinary noOrigin,
    empty_verdict p fd mode ph stage folds owner _ empty ordinary noOrigin]
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by simp [elabProgram,elabStruct]
  simp only [checkSignature, validTy_names _ _ names, typeError_names _ _ names]

/-- The selected free-function and method actions include their convention,
receiver and operator shape checks. Each action preserves its entire verdict. -/
theorem checkFun_empty (p : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage)
    (empty : fd.body = []) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out)
    (valueResult : fd.origin = none) (phase : ph ≠ .inst) :
    checkFun (elabProgram p) mode ph stage (elabFun p fd) = checkFun p mode ph stage fd := by
  have conv : checkConventions (elabFun p fd).name (elabFun p fd).params = checkConventions fd.name fd.params := rfl
  have fn : checkFunctionName (elabFun p fd) = checkFunctionName fd := rfl
  simp only [checkFun, fn, conv, checkBody_empty_elabProgram p fd mode ph stage false (some none) empty ordinary valueResult phase]

theorem checkMethod_empty (p : Program) (s : Name) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage)
    (empty : fd.body = []) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out)
    (valueResult : fd.origin = none) (phase : ph ≠ .inst) :
    checkMethod (elabProgram p) mode ph stage s (elabFun p fd) = checkMethod p mode ph stage s fd := by
  have op : operatorMisfit (elabFun p fd) = operatorMisfit fd := rfl
  have shape : checkMethodShape s (elabFun p fd) = checkMethodShape s fd := rfl
  have ps : (elabFun p fd).params = fd.params := rfl
  have rs : (elabFun p fd).result = fd.result := rfl
  have os : (elabFun p fd).origin = none := valueResult
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by
    simp [elabProgram,elabStruct]
  have nm : (elabFun p fd).name = fd.name := rfl
  simp only [checkMethod, methodSignature, checkSignature, originNames, Option.getD_none, ps, rs, os, nm,
    memberParams_names _ _ names,
    valueResult, op, shape, ownedByValue, List.any_nil, Bool.false_and, Bool.false_eq_true, ite_false,
    validTy_names _ _ names, typeError_names _ _ names,
    checkBody_empty_elabProgram p fd mode ph stage false (some (some s)) empty ordinary valueResult phase]

theorem good_origin (p : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage) (folds : Bool) (owner : Option (Option Name))
    (empty : fd.body = []) (events : List InstEvent) (valid : checkBody p mode ph stage fd folds owner = .ok (none,events)) : fd.origin = none := by
  let byValue := Thunk.mk fun _ : Unit => owner.any (fun o => resolvesBefore p (o,fd.name))
  cases sig : checkSignature p fd <;> simp only [checkBody,sig,Bind.bind,Except.bind] at valid
  next err => cases valid
  next _ =>
    cases origin : checkOrigin p fd byValue with
    | error err => simp only [byValue] at origin; rw [origin] at valid; cases valid
    | ok token =>
      have same := origin
      simp only [byValue] at same
      rw [same] at valid
      cases h : fd.origin with
      | none => rfl
      | some os =>
        simp [empty,checkBlock,h,exitOutside_nil] at valid
        simp [StateT.bind, StateT.run, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
          Except.pure, bind, Except.bind] at valid

/-- An empty free function that succeeds without a missing return carries
its exact verdict into the lowered program under both type and flow. -/
theorem checkFun_accepted_empty (p : Program) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage)
    (empty : fd.body = []) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out) (events : List InstEvent)
    (valid : checkFun p mode ph stage fd = .ok (none,events)) (phase : ph ≠ .inst) :
    checkFun (elabProgram p) mode ph stage (elabFun p fd) = .ok (none,events) := by
  cases hn : checkFunctionName fd with
  | error err => simp only [checkFun,hn,Bind.bind,Except.bind] at valid; cases valid
  | ok nameToken =>
    cases h : checkConventions fd.name fd.params with
    | error err => simp only [checkFun,hn,h,Bind.bind,Except.bind] at valid; cases valid
    | ok token =>
      have checked : checkBody p mode ph stage fd false (some none) = .ok (none,events) := by
        simpa only [checkFun,hn,h,Bind.bind,Except.bind] using valid
      rw [checkFun_empty p fd mode ph stage empty ordinary (good_origin _ _ _ _ _ _ _ empty _ checked) phase]
      exact valid

/-- The same rule holds at a method, including the receiver, convention and
operator-arity checks, for a declaration whose parameters are not `out`. The
original successful verdict and that convention fact are assumed. -/
theorem checkMethod_accepted_empty (p : Program) (s : Name) (fd : FunDecl) (mode : Bool) (ph : Phase) (stage : Stage)
    (empty : fd.body = []) (ordinary : ∀ a ∈ fd.params, a.conv ≠ .out) (events : List InstEvent)
    (valid : checkMethod p mode ph stage s fd = .ok (none,events)) (phase : ph ≠ .inst) :
    checkMethod (elabProgram p) mode ph stage s (elabFun p fd) = .ok (none,events) := by
  cases h : methodSignature p s fd (Thunk.mk fun _ => resolvesBefore p (some s, fd.name)) with
  | error err => simp only [checkMethod,h,Bind.bind,Except.bind] at valid; cases valid
  | ok token =>
    have checked : checkBody p mode ph stage fd false (some (some s)) = .ok (none,events) := by
      simpa only [checkMethod,h,Bind.bind,Except.bind,Pure.pure,Except.pure] using valid
    rw [checkMethod_empty p s fd mode ph stage empty ordinary (good_origin _ _ _ _ _ _ _ empty _ checked) phase]
    exact valid

end MojoGrimoire.Check.FunctionExitPreservation
