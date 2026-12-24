import MojoGrimoireProofs.Soundness.InitializerStore

/-!
A write to a path of the receiver. Evaluation locates the path without
indices, reads the old part, stores the narrowed value and destroys the
old part if it held a value. Even a repeated scalar write is safe.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

variable {prog : Program} {name : Name} {p : Place} {t : Ty} {m : Machine} {loc : Nat}
  {val : Value} {pending : List Path}

/-- After evaluating the source, only the receiver changes. Evaluation
itself may have overwritten ordinary parameters or allocated new cells. -/
theorem writeReceiverField {e : Expr} {rest : Env} (ok : checkProgram prog = .ok ())
    (path : ReceiverField prog name p t) (takes : takesValue e = false)
    (slot : m.store[loc]? = some val) (ready : ReceiverPathReady prog (.struct name) pending val)
    (prior : val.empty = true ∨ t = .int ∨ t = .bool)
    (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc) {fuel : Nat}
    (value : ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) e true) m
      (fun w store => WholeValue prog t w ∧ Overwrites rest m.store store))
    (refs : Bool) :
    Executes (execStmt prog fuel refs (receiverEnv name loc rest) (.assign p e)) m
      (fun env store => env = receiverEnv name loc rest ∧ ∃ next,
        Overwrites rest (m.store.setIfInBounds loc next) store ∧
        ReceiverPathReady prog (.struct name) (initPart prog pending (.struct name) (splitPlace p).2) next) := by
  cases fuel with
  | zero => exact Executes.out _ _
  | succ n =>
    obtain ⟨old, part, typed⟩ := InitializerValue.getField path.declared ready.typed
    let r : Ref := ⟨loc, (splitPlace p).2.map Step.field⟩
    have lookup : (receiverEnv name loc rest).lookup "self" =
        some ⟨⟨loc, []⟩, false, .struct name, false⟩ := rfl
    have ordinary : Interp.intElem prog (receiverEnv name loc rest) p = none := by
      have steps := path.steps
      cases p <;> first | rfl | simp [fieldSteps] at steps
    have made : (Stmt.assign p e).unmade? = none := by
      cases p with
      | var x => exact (path.field x rfl).elim
      | _ => rfl
    rw [execStmt, made]
    apply Executes.nested 1
    simp only [assignTo, (splitPlace_fields path.steps).1, lookup, Option.any_some, Bool.false_eq_true, ite_false,
      ordinary, fixIndices_fields _ _ path.steps, locatedDrops_self, pure_bind, bind_assoc, takes, storeInto]
    apply (value n (Nat.lt_succ_self n)).bind
    rintro w mid ⟨whole, grown⟩
    obtain ⟨next, set, built⟩ := InitializerValue.setField path.declared (acceptedFieldsDistinct ok)
      ready.typed whole.narrow
    have preserved := (grown.outside (getElem?_eq_some_iff.mp slot).choose away).trans slot
    apply (placeRef_fields (prog := prog) lookup mid p _ n path.declared path.steps).bindExec
    apply (inspectPart (m := mid) (r := r) preserved part).bindExec
    have writes : Executes (writeRef r w.narrow) mid
        (fun _ store => Overwrites rest (m.store.setIfInBounds loc next) store) := by
      intro depth
      rw [writeRun (r := r) (m := {mid with depth}) preserved set]
      exact ⟨rfl, grown.setReceiver loc next⟩
    apply writes.bind
    intro _ state held
    have done := ready.set set built whole.narrow
    rcases oldField typed part prior with empty | scalar
    · simp only [empty]
      exact Executes.pure ⟨rfl, next, held, done⟩
    · simp only [(WholeValue.scalar (prog := prog) scalar).notEmpty]
      exact (destroyScalar scalar prog n state).bindExec (Executes.pure ⟨rfl, next, held, done⟩)

end MojoGrimoire.Soundness
