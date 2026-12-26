import MojoGrimoireProofs.Soundness.InitializerWrite
import MojoGrimoireProofs.Soundness.InitializerAssignCheck

/-!
A scalar field of the receiver can be read before the entire receiver is
initialized. Successful validation of that read, at a reachable statement,
excludes pending paths that would leave the field blank.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {s : Check.State} {name : Name} {ps : List Param}
  {v : VarState} {p : Place} {t : Ty}

/-- In live flow validation, a successful initialization test excludes
an uninitialized part. -/
theorem requireInitLive (strict : Strict s) (v : VarState) (p : Place) :
    CheckReads (requireInit v p) s (fun _ => initialized v.uninit (splitPlace p).2 = true) := by
  rw [Check.requireInit_eq]
  split
  · rename_i h
    exact CheckReads.pure _ (Bool.and_eq_true_iff.mp h).1
  · intro c a next ok
    simp [Check.flowThrow_run, strict.1, strict.2, show (Phase.flow == Phase.flow) = true from rfl] at ok

/-- An initialization test only reads the state, and in live flow
validation its success excludes an uninitialized part. -/
theorem requireInitPhase (v : VarState) (p : Place) :
    CheckReads (requireInit v p) s (fun _ => Strict s → initialized v.uninit (splitPlace p).2 = true) :=
  fun c a next ok => ⟨(requireInitReads v p s c a next ok).1, fun strict => (requireInitLive strict v p c a next ok).2⟩

/-- Validating a read of a scalar receiver field establishes that the
field is initialized, at a reachable statement, without changing the state. -/
theorem ReceiverFrame.read (frame : ReceiverFrame name ps s v)
    (path : ReceiverField prog name p t) (scalar : t = .int ∨ t = .bool) (asRef : Bool) :
    CheckReads (checkExprAs prog asRef (.place p)) s
      (fun u => u = t ∧ (Strict s → initialized v.uninit (splitPlace p).2 = true)) := by
  have typed : pathTy prog v.ty p = some t := by rw [frame.typed]; exact path.typed
  have read : CheckReads (readPlace prog p) s
      (fun u => u = t ∧ (Strict s → initialized v.uninit (splitPlace p).2 = true)) := by
    rw [Check.readPlace_eq]
    apply CheckReads.bind (placeTyFields frame.found path.steps typed)
    rintro _ rfl
    refine CheckReads.bind (P := fun _ => Strict s → initialized v.uninit (splitPlace p).2 = true)
      (fun c a next ok => ?_) fun _ ready =>
        CheckReads.bind (roomReads prog s p) fun _ _ => CheckReads.pure _ ⟨rfl, ready⟩
    exact requireInitPhase v p c a next (Check.requireReadable_init (s := {s with changes := c})
      (by rw [(splitPlace_fields path.steps).1]; exact frame.found) (by simp [frame.out]) (by simp [frame.out]) ok)
  refine ScalarCheck.placeUse (Q := fun u => u = t ∧ (Strict s → initialized v.uninit (splitPlace p).2 = true))
    (checkIndicesFields prog s path.steps) ?_
    (fun u typed => by rcases scalar with h | h <;> rw [typed.1, h] <;> rfl) false none false
  cases asRef
  case true => rw [Check.usePlace_true]; exact read
  rw [Check.usePlace_false, Check.copyPlace_eq]
  apply CheckReads.bind read
  rintro _ ⟨rfl, ready⟩
  apply CheckReads.bind (CheckReads.ofRun (post := fun _ => True) (fun _ => ScalarCheck.implicitScalar scalar) trivial)
  exact fun _ _ => CheckReads.pure _ ⟨rfl, ready⟩

/-- At every fuel, reading such a field returns a whole scalar or
exhausts the evaluation budget. -/
theorem readReceiverField {m : Machine} {loc : Nat} {val : Value} {pending : List Path}
    (ok : checkProgram prog = .ok ()) (structs : PlainStructs prog) (path : ReceiverField prog name p t)
    (scalar : t = .int ∨ t = .bool) (slot : m.store[loc]? = some val) (ready : ReceiverPathReady prog (.struct name) pending val)
    (filled : initialized pending (splitPlace p).2 = true) (rest : Env) (fuel : Nat) :
    Gives (evalExpr prog fuel (receiverEnv name loc rest) (.place p)) m (WholeValue prog t) := by
  obtain ⟨w, part, whole⟩ := ready.read ok structs path.declared filled
  have lookup : (receiverEnv name loc rest).lookup "self" =
      some ⟨⟨loc, []⟩, false, .struct name, false, some .out⟩ := rfl
  obtain ⟨v, sv, read⟩ := fieldValue (prog := prog) (m := m) lookup
    (by simp [partAt, slot, Value.part]) path.declared path.steps part (whole.toScalar scalar) fuel
  exact ⟨v, .scalar sv, read⟩

end MojoGrimoire.Soundness
