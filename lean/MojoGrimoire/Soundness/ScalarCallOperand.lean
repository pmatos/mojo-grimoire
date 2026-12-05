import MojoGrimoire.Soundness.CheckerReads
import MojoGrimoire.Soundness.ScalarCheck
import MojoGrimoire.Soundness.ScalarTyping
import MojoGrimoire.Soundness.ScalarArgCheck

/-!
Validating a call with scalar arguments, in a program of scalar
functions, wherever it appears: as a statement, as an operand or as a
value. Every step of the check reads the state and changes nothing: the
arguments are passed by value, so none is a location that another could
alias or the call change. Success finds the function that the call runs,
which no variable hides, and types each argument at its parameter's type
and the call at the function's result type. The call gives no reference,
so the check is the same however the call's value is used.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- In a frame of scalars, a successful check that rejects a called
variable finds no variable of the name `f`: neither an `Int` nor a `Bool`
can be called. -/
theorem rejectCalledVar_unbound (prog : Program) {s : Check.State} (f : Name) (typing : CheckM Unit)
    (locals : ∀ v ∈ s.vars, v.ty = .int ∨ v.ty = .bool) :
    CheckReads (rejectCalledVar prog f typing) s (fun _ => s.vars.find? (·.name == f) = none) := by
  unfold rejectCalledVar findVar
  apply CheckReads.bind (P := fun r => r = s.vars.find? (·.name == f))
  · exact CheckReads.bind (CheckReads.get s) fun _ same => same ▸ CheckReads.pure _ rfl
  rintro _ rfl
  cases found : s.vars.find? (·.name == f) with
  | none => exact (CheckReads.rejectMisfit _ _ _).weaken fun _ _ => rfl
  | some v =>
    rcases locals v (List.mem_of_find?_eq_some found) with ty | ty <;>
      simp only [Option.map_some, ty, lacks, hasMethod] <;> exact CheckReads.rejectAfter _ _

/-- A step that restores the state it started from reads it. -/
theorem setBack {α : Type} (x : CheckM α) (s : Check.State) :
    CheckReads (x >>= fun _ => set s) s (fun _ => True) := by
  intro b s' ok
  change (x s).bind _ = _ at ok
  cases hx : x s with
  | error err => simp [hx, Except.bind] at ok
  | ok pair =>
    rw [hx] at ok
    change Except.ok ((), s) = _ at ok
    cases ok
    exact ⟨rfl, trivial⟩

/-- Typing the arguments of a call before its first, a place, restores
the state. -/
theorem typeFirstReads (prog : Program) (f : Name) (recv : CheckM Unit)
    (rest : List (Expr × CheckM Ty)) (s : Check.State) :
    CheckReads (typeFirst prog f recv rest) s (fun _ => True) := by
  unfold typeFirst
  apply CheckReads.bind (CheckReads.get s)
  rintro _ rfl
  dsimp only
  have restore (t : Check.State) : CheckReads (set t : CheckM PUnit) t (fun _ => True) :=
    fun _ _ ok => by
      cases ok
      exact ⟨rfl, trivial⟩
  split
  · exact setBack _ _
  · split
    · exact setBack _ _
    · exact restore _

/-- Looking up a variable reads the state. -/
theorem lookupReads (x : Name) (s : Check.State) :
    CheckReads (Check.lookup x) s (fun _ => True) := by
  unfold Check.lookup findVar
  apply CheckReads.bind (P := fun _ => True)
  · exact CheckReads.bind (CheckReads.get s) fun _ _ => CheckReads.pure _ trivial
  · intro r _
    cases r <;> first | exact CheckReads.fail _ | exact CheckReads.pure _ trivial

/-- Requiring that the receiver of an in-place method may change reads
the state. -/
theorem requireInPlaceReads (f : Name) (args : List Expr) (s : Check.State) :
    CheckReads (requireInPlace f args) s (fun _ => True) := by
  unfold requireInPlace
  split
  · unfold requireMutable
    apply CheckReads.bind (lookupReads _ s)
    intro _ _
    split
    · exact CheckReads.pure _ trivial
    · exact CheckReads.fail _
  · exact CheckReads.pure _ trivial

/-- No location to check for aliasing reads the state. -/
theorem exclusiveNil (s : Check.State) : CheckReads (checkExclusive []) s (fun _ => True) :=
  CheckReads.pure _ trivial

/-- Checking again, once every argument is evaluated, the variables that
scalar arguments are read from reads the state: no change was recorded
since they were checked. -/
theorem scalarRecheckLocs {prog : Program} {s : Check.State} (mode : ScalarMode s)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access ∧ (v.ty = .int ∨ v.ty = .bool)) (args : List Expr)
    (scalar : ∀ a ∈ args, scalarExpr a = true) :
    CheckReads (recheckLocs prog (args.map fun a => (ScalarCheck.scalarPlaces a, s.changes.length))) s
      (fun _ => True) := by
  unfold recheckLocs
  induction args with
  | nil => exact CheckReads.pure _ trivial
  | cons a rest ih =>
    simp only [List.map_cons]
    apply CheckReads.bind (P := fun _ => True) _ fun _ _ => ih fun b mem => scalar b (.tail _ mem)
    cases a with
    | place p =>
      have hv : ∃ x, p = .var x := by
        have h := scalar _ (.head _)
        cases p <;> first | exact ⟨_, rfl⟩ | simp [scalarExpr] at h
      obtain ⟨x, rfl⟩ := hv
      exact ScalarCheck.recheckOne rfl (ScalarCheck.variableUse mode locals true)
    | _ => exact CheckReads.pure _ trivial

/-- Checking again the literals among scalar arguments reads the state:
there are none. -/
theorem scalarRecheckLiterals (prog : Program) (s : Check.State) :
    ∀ (args : List Expr) (ks : List Nat), (∀ a ∈ args, scalarExpr a = true) →
      CheckReads (recheckLiterals prog args ks) s (fun _ => True)
  | a :: rest, k :: ks, scalar => by
    rw [recheckLiterals]
    rw [ScalarCheck.scalarLiteralLocs (scalar a (.head _)), pure_bind, List.forIn_nil, pure_bind]
    exact scalarRecheckLiterals prog s rest ks fun b mem => scalar b (.tail _ mem)
  | [], _, _ | _ :: _, [], _ => by rw [recheckLiterals.eq_def]; exact CheckReads.pure _ trivial

/-- A call to a function with scalar parameters changes no argument's
place: none is passed `mut`. -/
theorem scalarChangedArgs {prog : Program} {s : Check.State} :
    ∀ (params : List Param) (args : List Expr), (∀ prm ∈ params, scalarParam prm = true) →
      CheckReads (changedArgs prog params args) s (· = [])
  | [], _, _ => by rw [changedArgs.eq_def]; exact CheckReads.pure _ rfl
  | _ :: _, [], _ => by rw [changedArgs.eq_def]; exact CheckReads.pure _ rfl
  | prm :: prms, a :: rest, params => by
    rw [changedArgs]
    apply CheckReads.bind (scalarChangedArgs prms rest fun q mem => params q (.tail _ mem))
    rintro _ rfl
    rcases (scalarParam_parts (params prm (.head _))).1 with h | h <;> rw [h] <;>
      exact CheckReads.pure _ rfl

/-- Checking a call in a program of scalar functions, from a frame of
scalar variables, with scalar arguments whose own checks read the state,
reads the state, however the call's value is used. Success finds the
function that the call runs, which no variable hides, one argument of its
parameter's type for each parameter, and types the call at the
function's result type. -/
theorem checkedCallOperand {prog : Program} {s : Check.State} {f : Name} {args : List Expr}
    (mode : ScalarMode s) (fragment : ScalarFunctions prog)
    (locals : ∀ v ∈ s.vars, ScalarAccess v.access ∧ (v.ty = .int ∨ v.ty = .bool))
    (scalar : scalarExpr (.call f args) = true)
    (argChecks : ∀ a ∈ args, ∀ ref,
      CheckReads (checkExprAs prog ref a) s (ScalarTypedAs prog (Strict s) s.vars a))
    (asRef late : Bool) (target : Option Place) (arg : Bool) :
    CheckReads (checkExprAs prog asRef (.call f args) late target arg) s
      (ScalarTypedAs prog (Strict s) s.vars (.call f args)) := by
  have scalarArgsAll : ∀ a ∈ args, scalarExpr a = true := fun a mem =>
    scalarArgs_mem (scalarCall_args scalar) mem
  have inner : ∀ fd, ScalarCallee prog f fd →
      CheckReads (do
        if let some err := arityMisfit .call f fd.params.length args.length then throw err
        Check.copyLast (checkArgs prog .call f .call fd.params args fd.params.length args.length)) s
      (fun ks => args.length = fd.params.length ∧
        (∀ a prm, (a, prm) ∈ args.zip fd.params → ScalarTypedAs prog (Strict s) s.vars a prm.ty) ∧
        ks = args.map fun a => (ScalarCheck.scalarPlaces a, s.changes.length)) := by
    intro fd callee
    split
    · exact CheckReads.fail _
    · exact CheckReads.copyLast (ScalarCheck.scalarArguments fragment .call f .call _ _ fd.params
        args callee.params scalarArgsAll argChecks)
  rw [checkExprAs.eq_def]
  dsimp only
  split
  all_goals (try (apply CheckReads.bind (typeFirstReads _ _ _ _ s); intro _ _))
  all_goals
    apply CheckReads.bind (requireInPlaceReads _ _ s)
    intro _ _
    apply CheckReads.bind (rejectCalledVar_unbound prog f _ fun v mem => (locals v mem).2)
    intro _ unbound
    split
    · rename_i sig hsig
      obtain ⟨fd, callee, rfl⟩ := fragment.signature hsig
      have result : ValueTy fd.result := by
        rcases fragment.result callee.mem with h | h | h <;> simp [ValueTy, h]
      simp only [funSig, findStruct_nil callee.noStructs, Option.isSome_none, Bool.false_eq_true, ite_false]
      apply CheckReads.bind (ScalarCheck.scalarLocationArgs fd.params _ callee.params)
      rintro _ rfl
      unfold callOrder
      simp only [bind_assoc]
      apply CheckReads.bind (CheckReads.typedFirst _ (inner fd callee))
      rintro ks ⟨arity, typed, rfl⟩
      apply CheckReads.bind (exclusiveNil s)
      intro _ _
      simp only [pure_bind, finishCall, recheckArgs, bind_assoc, lateGetter_nil fragment.1,
        Bool.and_false, finishGetterLoads,
        ScalarCheck.scalarGettersCleanup prog (scalarCall_args scalar), Bool.false_eq_true,
        ite_false, pure_bind]
      apply CheckReads.bind (scalarRecheckLocs mode locals _ scalarArgsAll)
      intro _ _
      apply CheckReads.bind (scalarRecheckLiterals prog s _ _ scalarArgsAll)
      intro _ _
      apply CheckReads.bind (scalarChangedArgs fd.params _ callee.params)
      rintro _ rfl
      simp only [List.forIn_nil, pure_bind, instCall, refResult, callee.origin, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ite_false]
      apply CheckReads.bind (P := fun _ => True)
      · apply CheckReads.bind (CheckReads.get s)
        rintro _ rfl
        rcases mode.phase with phase | phase <;> simp only [phase] <;> exact CheckReads.pure _ trivial
      · intro _ _
        exact CheckReads.pure _ (.call callee unbound result (scalarCall_test scalar)
          (scalarCall_notLen scalar) arity typed)
    · split
      · exact absurd ⟨rfl, by simp_all⟩ (scalarCall_notLen scalar)
      · simp only [lenCall]; exact CheckReads.rejectAfter _ _
      · exact CheckReads.rejectAfter _ _
      · exact CheckReads.fail _

end MojoGrimoire.Soundness
