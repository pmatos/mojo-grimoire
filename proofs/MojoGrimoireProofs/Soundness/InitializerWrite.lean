import MojoGrimoireProofs.Soundness.InitializerStore

/-!
A write to a path of the receiver. Evaluation locates the path without
indices, reads the old part, stores the narrowed value and destroys the
old part if it held a value. Even a repeated scalar write is safe.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A field path of `self`, with the same steps in validation and at run
time. The path has at least one field. -/
structure ReceiverField (prog : Program) (name : Name) (p : Place) (t : Ty) : Prop where
  steps : fieldSteps p = some ("self", (splitPlace p).2.map Step.field)
  field : ∀ x, p ≠ .var x
  typed : typeOfPath prog (.struct name) p = some t

variable {prog : Program} {name : Name} {p : Place} {t : Ty} {m : Machine} {loc : Nat}
  {val : Value} {pending : List Path}

theorem ReceiverField.declared (path : ReceiverField prog name p t) :
    FieldPath prog (.struct name) ((splitPlace p).2.map Step.field) t :=
  fieldPath_of_typeOf p _ t path.steps path.typed

/-- A place made of fields alone needs no index evaluation. -/
theorem fixIndices_fields (index : Expr → EvalM Int) (locate : Place → EvalM Ref) {root : Name} :
    ∀ {q : Place} {steps : List Step}, fieldSteps q = some (root, steps) →
      fixIndices index locate q = pure q
  | .var _, _, _ => rfl
  | .field q f, _, path => by
    simp only [fieldSteps, Option.map_eq_some_iff] at path
    obtain ⟨⟨_, _⟩, hq, eq⟩ := path
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, _⟩ := eq
    rw [fixIndices, fixIndices_fields index locate hq, pure_bind]
  | .index .., _, path | .transferred _, _, path => by simp [fieldSteps] at path

/-- Descending through an empty receiver by fields finds only empty parts. -/
theorem emptyFieldPath {old : Value} {path : Path} (empty : val.empty = true)
    (part : val.get (path.map Step.field) = some old) : old.empty = true := by
  induction path generalizing val with
  | nil => cases part; exact empty
  | cons f rest ih =>
    cases val with
    | uninit => cases part; rfl
    | struct s fs =>
      simp only [Value.empty, Bool.and_eq_true] at empty
      obtain ⟨w, found, read⟩ := Option.bind_eq_some_iff.mp part
      apply ih _ read
      have all := empty.2
      clear empty part
      induction fs with
      | nil => cases found
      | cons head fs ih =>
        obtain ⟨g, u⟩ := head
        simp only [Value.emptyFields, Bool.and_eq_true] at all
        simp only [List.lookup] at found
        split at found
        · cases found; exact all.1
        · exact ih found all.2
    | _ => cases empty

/-- An empty slot needs no destruction. At a scalar type, a slot that is
no longer empty always holds a complete value. -/
theorem oldField {old : Value} {path : Path}
    (typed : InitializerValue prog t old) (part : val.get (path.map Step.field) = some old)
    (prior : val.empty = true ∨ t = .int ∨ t = .bool) :
    old.empty = true ∨ ScalarValue t old := by
  rcases prior with empty | scalar
  · exact .inl (emptyFieldPath empty part)
  · cases typed with
    | uninit => exact .inl rfl
    | scalar h => exact .inr h
    | _ => rcases scalar with h | h <;> cases h

/-- After evaluating the source, only the receiver changes. Evaluation
itself may have overwritten ordinary parameters or allocated new cells. -/
theorem writeReceiverField {e : Expr} {rest : Env} (ok : checkProgram prog = .ok ())
    (path : ReceiverField prog name p t)
    (slot : m.store[loc]? = some val) (ready : ReceiverPathReady prog (.struct name) pending val)
    (prior : val.empty = true ∨ t = .int ∨ t = .bool)
    (away : ∀ b ∈ rest, b.2.ref.loc ≠ loc) {fuel : Nat}
    (value : ∀ n < fuel, Executes (evalExpr prog n (receiverEnv name loc rest) e) m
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
    rw [execStmt]
    apply Executes.nested 1
    simp only [assignTo, (splitPlace_fields path.steps).1, lookup, Bool.false_eq_true, ite_false,
      ordinary, fixIndices_fields _ _ path.steps, locatedDrops_self, pure_bind, bind_assoc]
    apply (value n (Nat.lt_succ_self n)).bind
    rintro w mid ⟨whole, grown⟩
    obtain ⟨next, set, built⟩ := InitializerValue.setField path.declared (acceptedFieldsDistinct ok)
      ready.typed whole.narrow
    have preserved := (grown.outside (getElem?_eq_some_iff.mp slot).choose away).trans slot
    apply (placeRef_fields (prog := prog) lookup mid p _ n path.steps).bindExec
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
