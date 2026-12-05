import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarCheckOperand
import MojoGrimoire.Soundness.ScalarTyping

/-!
Validating one argument of a call to a function with scalar parameters,
in a program of scalar functions. A scalar argument is passed by value,
so it is a location of no parameter: checking it reads the state, and
types it at its parameter's type. A variable is read once every argument
is checked, and so is checked again then; a variable read by value does
not change before that, since checking the other arguments changes
nothing.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

namespace ScalarCheck

/-- Comparing an argument's type with its parameter's reads the state,
and succeeds only when they are the same. -/
theorem expectSame {s : Check.State} (fit : Fit) (target t : Ty) :
    CheckReads (expectArg fit target t) s (fun _ => t = target) := by
  unfold expectArg
  by_cases h : target = t
  · subst h
    simp only [beq_self_eq_true]
    exact CheckReads.pure _ trivial
  · have ne : (target == t) = false := by simpa using h
    simp only [ne]
    exact CheckReads.fail _

/-- How many changes the state records reads it. -/
theorem markReads (s : Check.State) : CheckReads mark s (· = s.changes.length) :=
  CheckReads.bind (CheckReads.get s) (fun _ st => st ▸ CheckReads.pure _ rfl)

/-- Checking a variable by reference is reading its place. -/
theorem scalarCheckVariableRead (prog : Program) (x : Name) :
    checkExprAs prog true (.place (.var x)) = readPlace prog (.var x) := by
  rw [checkExprAs, indicesOf_var, pure_bind]
  rfl

/-- Checking a variable by value is copying its place. -/
theorem scalarCheckVariableCopy (prog : Program) (x : Name) :
    checkExprAs prog false (.place (.var x)) = copyPlace prog (.var x) := by
  rw [checkExprAs, indicesOf_var, pure_bind]
  rfl

/-- In a program of scalar functions, a call has no location of its own:
it reads no getter late and returns no reference. -/
theorem locOfAs_call {prog : Program} (fragment : ScalarFunctions prog) (f : Name)
    (args : List Expr) (st : Bool) (mutableOf : Place → CheckM Bool) :
    (do pure (((← locOfAs prog st (.call f args) mutableOf).map (·.1)).getD []) :
      CheckM (List Place)) = pure [] := by
  simp only [locOfAs]
  cases h : callSig prog f with
  | error =>
    funext s
    simp only [findVar, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind]
    cases (List.find? (fun x => x.name == f) s.vars).isSome <;> rfl
  | ok sig =>
    obtain ⟨fd, callee, rfl⟩ := fragment.signature h
    funext s
    simp only [findVar, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, Except.pure, Except.bind, funSig, callee.origin]
    cases (List.find? (fun x => x.name == f) s.vars).isSome <;> rfl

/-- In a program of scalar functions, a call has no place for a later
operand to change before it is read. -/
theorem lateLocs_call {prog : Program} (fragment : ScalarFunctions prog) (f : Name)
    (args : List Expr) : lateLocs prog (.call f args) = pure [] := by
  simp only [lateLocs, lateGetter_nil fragment.1, Bool.false_eq_true, ite_false, locsOf, locOf]
  funext s
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get]
  exact congrFun (locOfAs_call fragment f args s.strictOrigins passedMutable) s

/-- The only late location of a scalar expression is its top-level variable. -/
def scalarPlaces : Expr → List Place
  | .place p => [p]
  | _ => []

/-- A scalar expression is read late only from its top-level variable. -/
theorem scalarLateLocs {prog : Program} (fragment : ScalarFunctions prog) {e : Expr}
    (scalar : scalarExpr e = true) : lateLocs prog e = pure (scalarPlaces e) := by
  cases e <;> first | rfl | (solve | cases scalar) |
    (simp only [lateLocs, locsOf, locOf, locOfAs, scalarPlaces]; rfl) | skip
  exact lateLocs_call fragment _ _

/-- A place checked when the state recorded its last change is unchanged. -/
theorem unchangedAtMark (prog : Program) (s : Check.State) (p : Place) :
    CheckReads (requireUnchanged prog p s.changes.length) s (fun _ => True) := by
  unfold requireUnchanged
  apply CheckReads.bind (CheckReads.get s)
  rintro now rfl
  simp only [List.drop_length, List.isEmpty_nil, ↓reduceIte]
  exact CheckReads.pure _ trivial

/-- Checking again the place a scalar operand is read from reads the state. -/
theorem recheckOne {prog : Program} {s : Check.State} {e : Expr}
    (scalar : scalarExpr e = true)
    (value : CheckReads (checkExprAs prog true e) s (ScalarTypedAs prog (Strict s) s.vars e)) :
    CheckReads ((scalarPlaces e).forM fun p => do
      let _ ← readPlace prog p
      requireUnchanged prog p s.changes.length) s (fun _ => True) := by
  cases e using scalarExpr_induct with
  | case1 | case2 | case4 | case5 | case6 => exact CheckReads.pure _ trivial
  | case3 x =>
    rw [scalarCheckVariableRead] at value
    simp only [scalarPlaces, List.forM_eq_forM, List.forM_cons, List.forM_nil, bind_assoc]
    apply CheckReads.bind value
    intro _ _
    apply CheckReads.bind (unchangedAtMark prog s _)
    intro _ _; exact CheckReads.pure _ trivial
  | case7 _ other => simp [other] at scalar

/-- A scalar operand is no literal read late. -/
theorem scalarLiteralLocs {e : Expr} (he : scalarExpr e = true) (prog : Program) :
    literalLocs prog e = pure [] := by cases e <;> first | rfl | cases he

/-- Checking an operand as a value of the type `t`, with the retry after
an implicit copy, reads the state and types the operand at `t` when its
first check does: the retry never succeeds. -/
theorem resultCopyRetry {prog : Program} {s : Check.State} {e : Expr} (fit : Fit) (t : Ty)
    (check : Bool → CheckM Ty) (retry : CheckM Bool)
    (first : CheckReads (check false) s (ScalarTypedAs prog (Strict s) s.vars e)) :
    CheckReads (resultCopyLast e fit t check retry) s
      (fun _ => ScalarTypedAs prog (Strict s) s.vars e t) := by
  unfold resultCopyLast
  apply CheckReads.bind (P := ScalarTypedAs prog (Strict s) s.vars e)
  · apply CheckReads.catchAll first
    intro err
    dsimp only
    repeat' first | exact CheckReads.fail _ | (apply CheckReads.afterAny; intro _ _) | split
  · intro u typed
    exact (expectSame fit t u).weaken fun _ ht => ht ▸ typed

/-- Reading a scalar variable, by reference or by value, reads the state
and gives its type, and its initialization where the checker validates
ownership. -/
theorem variableUse {prog : Program} {s : Check.State} {x : Name} (mode : ScalarMode s)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access ∧ (v.ty = .int ∨ v.ty = .bool)) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef (.place (.var x))) s
      (ScalarTypedAs prog (Strict s) s.vars (.place (.var x))) := by
  intro t s' ok
  cases found : s.vars.find? (·.name == x) with
  | none => rw [unknownVariable found] at ok; contradiction
  | some v =>
    obtain ⟨access, scalar⟩ := locals v (List.mem_of_find?_eq_some found)
    obtain ⟨rfl, rfl, init⟩ := checkedVariableAs mode found access scalar ok
    exact ⟨rfl, .var found scalar init⟩

/-- Checking a scalar argument passed to a scalar parameter reads the
state, types the argument at the parameter's type, and gives the places
it is read from once every argument is evaluated, with the changes
recorded so far. -/
theorem scalarArgument {prog : Program} {s : Check.State} {b : Expr} {prm : Param}
    (fragment : ScalarFunctions prog) (scalar : scalarExpr b = true) (param : scalarParam prm = true)
    (fit : Fit) (callee : Name) (load : ArgLoad)
    (value : ∀ ref, CheckReads (checkExprAs prog ref b) s (ScalarTypedAs prog (Strict s) s.vars b)) :
    CheckReads (checkArg prog fit callee prm load b) s
      (fun l => ScalarTypedAs prog (Strict s) s.vars b prm.ty ∧ l = (scalarPlaces b, s.changes.length)) := by
  obtain ⟨conv, _⟩ := scalarParam_parts param
  have byValue : passedByValue prog prm = true := passedByValue_scalar param
  have takeValue (arg : checkArg prog fit callee prm load b = do
        resultCopyLast b fit prm.ty (checkExprAs prog · b) (returnsRef prog b)
        let k ← mark
        pure (← lateLocs prog b, k)) :
      CheckReads (checkArg prog fit callee prm load b) s
        (fun l => ScalarTypedAs prog (Strict s) s.vars b prm.ty ∧
          l = (scalarPlaces b, s.changes.length)) := by
    rw [arg]
    apply CheckReads.bind (resultCopyRetry fit prm.ty (checkExprAs prog · b) _ (value false))
    intro _ typed
    apply CheckReads.bind (markReads s)
    intro k hk
    rw [scalarLateLocs fragment scalar, pure_bind]
    exact CheckReads.pure _ ⟨typed, by rw [hk]⟩
  have notOut : (prm.conv == .out || prm.conv == .deinit) = false := by
    rcases conv with h | h <;> simp [h]
  have notMut : (prm.conv == .mutable) = false := by
    rcases conv with h | h <;> simp [h]
  cases b using scalarExpr_induct with
  | case1 | case2 | case4 | case5 | case6 =>
    apply takeValue
    rw [checkArg.eq_def]
    simp only [passExprArg, byValue, notOut, notMut, ite_true, ite_false, Bool.false_eq_true,
      pure_bind, scalarExprModes fragment.1 scalar]
    rfl
  | case3 x =>
    rw [checkArg]
    simp only [indicesOf_var, pure_bind, passPlace]
    rcases conv with h | h
    · simp only [h]
      rw [show rejectIntElemArg prog Conv.read (.var x) (pure ()) = pure () from rfl, pure_bind,
        bind_assoc]
      have read := value true
      rw [scalarCheckVariableRead] at read
      apply CheckReads.bind read
      intro t typed
      apply CheckReads.bind (expectSame fit prm.ty t)
      rintro _ rfl
      apply CheckReads.bind (markReads s)
      intro k hk
      exact CheckReads.pure _ ⟨typed, by rw [hk]; rfl⟩
    · simp only [h]
      rw [show rejectIntElemArg prog Conv.owned (.var x) (pure ()) = pure () from rfl, pure_bind,
        bind_assoc]
      have read := value false
      rw [scalarCheckVariableCopy] at read
      apply CheckReads.bind read
      intro t typed
      apply CheckReads.bind (expectSame fit prm.ty t)
      rintro _ rfl
      apply CheckReads.bind (markReads s)
      intro k hk
      exact CheckReads.pure _ ⟨typed, by rw [hk]; rfl⟩
  | case7 _ other => simp [other] at scalar

/-- Checking the scalar arguments of a call against scalar parameters, in
order, reads the state, finds one argument for each parameter, types each
at its parameter's type, and gives the places each is read from. -/
theorem scalarArguments {prog : Program} {s : Check.State} (fragment : ScalarFunctions prog)
    (fit : Fit) (callee : Name) (load : ArgLoad) (n m : Nat) :
    ∀ (params : List Param) (args : List Expr), (∀ prm ∈ params, scalarParam prm = true) →
      (∀ a ∈ args, scalarExpr a = true) →
      (∀ a ∈ args, ∀ ref, CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a)) →
      CheckReads (checkArgs prog fit callee load params args n m) s (fun ls =>
        args.length = params.length ∧
        (∀ a prm, (a, prm) ∈ args.zip params → ScalarTypedAs prog (Strict s) s.vars a prm.ty) ∧
        ls = args.map fun a => (scalarPlaces a, s.changes.length))
  | [], [], _, _, _ => by
    rw [checkArgs]
    exact CheckReads.pure _ ⟨rfl, by simp, rfl⟩
  | [], _ :: _, _, _, _ | _ :: _, [], _, _, _ => by
    rw [checkArgs] <;> first | exact CheckReads.fail _ | (intros; simp_all)
  | prm :: prms, a :: rest, params, scalar, value => by
    rw [checkArgs]
    apply CheckReads.bind (scalarArgument fragment (scalar a (.head _)) (params prm (.head _)) fit
      callee load (value a (.head _)))
    rintro l ⟨typed, rfl⟩
    apply CheckReads.bind (scalarArguments fragment fit callee load n m prms rest
      (fun q mem => params q (.tail _ mem)) (fun b mem => scalar b (.tail _ mem))
      (fun b mem => value b (.tail _ mem)))
    rintro ls ⟨length, typedRest, rfl⟩
    refine CheckReads.pure _ ⟨by simp [length], fun b q mem => ?_, rfl⟩
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | mem
    · exact typed
    · exact typedRest b q mem

/-- Scalar arguments passed to scalar parameters are no locations that
another argument could alias: each is passed by value. -/
theorem scalarLocationArgs {prog : Program} {s : Check.State} :
    ∀ (params : List Param) (args : List Expr), (∀ prm ∈ params, scalarParam prm = true) →
      CheckReads (locationArgs prog params args) s (· = [])
  | [], _, _ => by rw [locationArgs.eq_def]; exact CheckReads.pure _ rfl
  | _ :: _, [], _ => by rw [locationArgs.eq_def]; exact CheckReads.pure _ rfl
  | prm :: prms, a :: rest, params => by
    have byValue : passedByValue prog prm = true := passedByValue_scalar (params prm (.head _))
    rw [locationArgs]
    apply CheckReads.bind (scalarLocationArgs prms rest fun q mem => params q (.tail _ mem))
    rintro _ rfl
    simp only [byValue, ite_true]
    exact CheckReads.pure _ rfl

end ScalarCheck

end MojoGrimoire.Soundness
