import MojoGrimoire.Check.ElaborationReceiverExit
import MojoGrimoire.Check.ElaborationInitReceiver
import MojoGrimoire.Check.ElaborationDeinitBody
import MojoGrimoire.Check.ElaborationSwapBase
import MojoGrimoire.Check.EnvCases

/-!
The checks of an initializer's or a destructor's body after its block: it
returns nothing, so no return is ever missing, and where its end is
reachable the tests of a return apply to every binding. Given what the
statement simulation of the remaining parts of #38 gives for the block
(`ReceiverBlocks`), the type and flow results of these bodies carry over to
the elaborated program. For an initializer the record of `self` is the
same in both programs, and its tests carry over. For a destructor the
results take any relation between the two receivers that carries those
tests over; one that holds whenever `self` stays in place is that the
elaborated `self` ends destroyed field by field.
-/

namespace MojoGrimoire.Check.ReceiverPreservation

open MojoGrimoire.Core MojoGrimoire.Elab PassBodyPreservation ValidationPreservation

/-- What the statement simulation of #38's remaining steps gives for the
block of a receiver's body: from the real entry state, an accepted source
block whose return passes where its end is reachable gives an accepted
elaborated block that reaches its end exactly when
the source block does, with the tests of a return active exactly when they
are in the source and at the same stage. Its bindings other than `self`
pass those tests whenever all of the source's bindings do, and where those
tests apply its `self` is related to the source's by `Receiver`. -/
def ReceiverBlocks (src low : Program) (fd fd' : FunDecl) (s : State) (Receiver : VarState → VarState → Prop) : Prop :=
  ∀ t, (checkBlock src fd fd.body).run s = .ok ((), t) →
    (t.live = true → ∃ u t₂, (checkExit src).run t = .ok (u, t₂)) →
    ∃ t', (checkBlock low fd' fd'.body).run s = .ok ((), t') ∧ t'.live = t.live ∧ ExitActive t' = ExitActive t ∧
      t.stage = .ends ∧ t'.stage = .ends ∧
      ((∀ v ∈ t.vars, ExitBinding src v) → ∀ v ∈ t'.vars, v.name ≠ "self" → ExitBinding low v) ∧
      (ExitActive t = true → ∀ v' ∈ t'.vars, v'.name = "self" → ∃ v ∈ t.vars, v.name = "self" ∧ Receiver v v')

theorem exit_inactive (p : Program) (s : State) (active : ExitActive s = false) :
    (checkExit p).run s = .ok ((), s) := by
  unfold checkExit flowCheck flowCheckAt
  have off : (s.live && (s.phase == .flow || s.allChecks) && (Stage.uses == .uses || s.stage == .ends)) = false := active
  simp only [StateT.run_bind, StateT.run_get, pure_bind, off, Bool.false_eq_true, ite_false]
  rfl

/-- What a body runs after its signature and origin are checked. -/
def bodyRun (p : Program) (fd : FunDecl) : CheckM (Option CheckError) := do
  checkBlock p fd fd.body
  if let some k := exitOutside fd.body then return some (CheckError.notInLoop k.keyword)
  if !(← get).live then return none
  if fd.result != Ty.noneType || fd.origin.isSome then return some (CheckError.missingReturn fd.name)
  checkExit p
  return none

theorem checkBody_run (p : Program) (mode : Bool) (ph : Phase) (st : Stage) (fd : FunDecl) (folds : Bool)
    (owner : Option (Option Name)) (resolved : List Name) :
    checkBody p mode ph st fd folds owner resolved = (do
      checkSignature p fd
      checkOrigin p fd (Thunk.mk fun _ => owner.any fun s => resolvesBefore p (s, fd.name))
      let (missing, s) ← (bodyRun p fd).run (initial p fd mode ph st folds resolved)
      pure (missing, s.events)) := rfl

theorem fieldless_elab (p : Program) : fieldless (elabProgram p) = fieldless p := by
  funext t
  cases t with
  | struct s =>
    simp only [fieldless, DeclPreservation.findStruct_eq]
    cases findStruct p s <;> rfl
  | _ => rfl

theorem initial_params {src low : Program} (fields : fieldless low = fieldless src)
    (fd fd' : FunDecl) (params : fd'.params = fd.params) (names : fd'.name = fd.name)
    (mode : Bool) (ph : Phase) (st : Stage) (folds : Bool) (resolved : List Name) :
    initial low fd' mode ph st folds resolved = initial src fd mode ph st folds resolved := by
  simp only [initial, bodyStates_congr fields params names]

/-- The block of a receiver's body decides its whole result once the
signature and origin agree: the body returns nothing, so its missing
return is none, and the tests of a return carry over binding by binding.
Neither body holds a `break` or `continue` outside a loop. -/
theorem receiver_body (src low : Program) (fields : fieldless low = fieldless src) (fd fd' : FunDecl) (mode : Bool) (ph : Phase) (folds : Bool)
    (resolved : List Name) (Receiver : VarState → VarState → Prop)
    (signature : checkSignature low fd' = checkSignature src fd)
    (origin : ∀ b, checkOrigin low fd' b = checkOrigin src fd b)
    (params : fd'.params = fd.params) (none : fd.result = .noneType) (none' : fd'.result = .noneType)
    (noOrigin : fd.origin = Option.none) (noOrigin' : fd'.origin = Option.none) (names : fd'.name = fd.name)
    (quiet : exitOutside fd.body = .none) (quiet' : exitOutside fd'.body = .none)
    (blocks : ReceiverBlocks src low fd fd' (initial src fd mode ph .ends folds resolved) Receiver)
    (receiver : ∀ v v', v.name = "self" → Receiver v v' → ExitBinding src v → ExitBinding low v') :
    ∀ r events, checkBody src mode ph .ends fd folds (resolved := resolved) = .ok (r, events) →
      ∃ emitted, checkBody low mode ph .ends fd' folds (resolved := resolved) = .ok (r, emitted) := by
  intro r events ok
  rw [checkBody_run] at ok ⊢
  rw [signature, origin, names, initial_params fields fd fd' params names]
  simp only [Option.any_none] at ok ⊢
  obtain ⟨_, sig, ok⟩ := bind_ok _ _ ok
  obtain ⟨_, org, ok⟩ := bind_ok _ _ ok
  simp only [sig, org, bind, Except.bind]
  obtain ⟨⟨m, s⟩, run, fin⟩ := bind_ok _ _ ok
  cases fin
  simp only [bodyRun, StateT.run_bind, quiet] at run
  obtain ⟨⟨_, t⟩, block, run⟩ := bind_ok _ _ run
  have result : (fd.result != Ty.noneType || fd.origin.isSome) = false := by simp [none, noOrigin]
  have result' : (fd'.result != Ty.noneType || fd'.origin.isSome) = false := by simp [none', noOrigin']
  simp only [StateT.run_get, pure_bind, result, Bool.false_eq_true, ite_false] at run
  have exitOk : t.live = true → ∃ u t₂, (checkExit src).run t = .ok (u, t₂) := by
    intro alive
    simp only [alive, Bool.not_true, Bool.false_eq_true, ite_false, StateT.run_bind] at run
    obtain ⟨⟨u, mid⟩, e, _⟩ := bind_ok _ _ run
    exact ⟨u, mid, e⟩
  obtain ⟨t', block', live, active, stage, stage', others, self⟩ := blocks t block exitOk
  have lowExit : t.live = true → (checkExit src).run t = .ok ((), t) → (checkExit low).run t' = .ok ((), t') := by
    intro alive srcExit
    cases on : ExitActive t
    · exact exit_inactive low t' (active.trans on)
    · have srcBindings := bindings_of_exit src t on stage () t srcExit
      apply exit_of_bindings
      intro v' mem
      by_cases named : v'.name = "self"
      · obtain ⟨v, inT, vn, rel⟩ := self on v' mem named
        exact receiver v v' vn rel (srcBindings v inT)
      · exact others srcBindings v' mem named
  simp only [bodyRun, StateT.run_bind, block', quiet', StateT.run_get, pure_bind, result', Bool.false_eq_true, ite_false]
  cases alive : t.live
  · simp only [alive, Bool.not_false, ite_true] at run
    cases run
    have dead : t'.live = false := live.trans alive
    refine ⟨t'.events, ?_⟩
    simp only [bind, Except.bind, dead, Bool.not_false, ite_true]
    rfl
  · simp only [alive, Bool.not_true, Bool.false_eq_true, ite_false, StateT.run_bind] at run
    obtain ⟨⟨u, mid⟩, srcExit, fin⟩ := bind_ok _ _ run
    have still : (checkExit src).run t = .ok ((), t) := by
      cases on : ExitActive t
      · exact exit_inactive src t on
      · exact exit_of_bindings src t (bindings_of_exit src t on stage u mid srcExit)
    rw [still] at srcExit
    cases srcExit
    cases fin
    have up : t'.live = true := live.trans alive
    refine ⟨t'.events, ?_⟩
    simp only [bind, Except.bind, up, Bool.not_true, Bool.false_eq_true, ite_false]
    have e := lowExit alive still
    unfold StateT.bind
    simp only [StateT.run] at e ⊢
    rw [e]
    rfl

theorem checkOrigin_elab (p : Program) (fd : FunDecl) (b : Thunk Bool) :
    checkOrigin (elabProgram p) (elabFun p fd) b = checkOrigin p fd b := by
  simp [checkOrigin, registerOrigins, elabFun, DeclPreservation.byValueIn_eq,
    DeclPreservation.registerOrigin_eq]

theorem checkSignature_deinit (p : Program) (s : Name) (b b' : List Stmt) :
    checkSignature (elabProgram p) (deinitDecl s b') = checkSignature p (deinitDecl s b) := by
  have names : (elabProgram p).structs.map StructDecl.name = p.structs.map StructDecl.name := by
    simp [elabProgram, elabStruct]
  simp only [checkSignature, deinitDecl, FunctionExitPreservation.validTy_names _ _ names,
    typeError_names _ _ names]
  rfl

/-- The receiver-agnostic frame that the statement simulation gives: a
binding whose name roots no slot in `owned` keeps its record. -/
def KeepsUnowned (owned : List Place) (v v' : VarState) : Prop :=
  (∀ q ∈ owned, (splitPlace q).1 ≠ v.name) → v' = v

/-- The slots that the elaborated initializer `fd` owns. -/
def initOwned (p : Program) (fd : FunDecl) : List Place :=
  union (ownedParams fd.params).reverse (declaredBlock (tempBlock p (paramEnv fd.params) 0 fd.body).1).reverse

/-- The `self` of an initializer roots no owned slot, so under the frame it
keeps its record and passes the same tests of a return. -/
theorem init_receiver (p : Program) (fd : FunDecl)
    (selfOut : ∀ prm ∈ fd.params, prm.name = "self" → prm.conv = .out)
    (fresh : Place.var "self" ∉ declaredBlock fd.body) (v v' : VarState) (named : v.name = "self")
    (frame : KeepsUnowned (initOwned p fd) v v') (pass : ExitBinding p v) : ExitBinding (elabProgram p) v' := by
  have same := frame (by rw [named]; exact init_unrooted p fd selfOut fresh)
  rw [same]; exact (exitBinding_elab p v).mpr pass

theorem init_shape_result (s : Name) (fd : FunDecl) (u : Unit) (shape : checkInitShape s fd = .ok u) :
    fd.result = .noneType ∧ fd.origin = none := by
  by_cases r : (fd.result == Ty.noneType && fd.origin.isNone) = true
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at r
    exact r
  · exfalso
    have rb : (fd.result == Ty.noneType && fd.origin.isNone) = false := Bool.eq_false_iff.mpr r
    unfold checkInitShape at shape
    cases recv : initReceiver s fd with
    | error e => simp [recv, bind, Except.bind] at shape
    | ok v =>
      unfold initReceiver at recv
      cases head : fd.params.head? with
      | none => simp [head] at recv
      | some self =>
        simp only [head, rb] at recv
        split at recv <;> cases recv

/-- The type results of an initializer carry over to the elaborated
program, given the statement simulation of its block that keeps every
binding rooting no owned slot, when every parameter named `self` is `out` and
its body declares no slot named `self`. -/
theorem init_types (p : Program) (strict : Bool) (s : Name) (fd : FunDecl)
    (selfOut : ∀ prm ∈ fd.params, prm.name = "self" → prm.conv = .out)
    (fresh : Place.var "self" ∉ declaredBlock fd.body)
    (quiet : exitOutside fd.body = none) (quiet' : exitOutside (elabFun p fd).body = none)
    (blocks : ReceiverBlocks p (elabProgram p) fd (elabFun p fd) (initial p fd strict .type .ends false (resolvedInOrder p))
      (KeepsUnowned (initOwned p fd))) :
    TypeResults (fun ph st => checkInit p strict ph st s fd)
      (fun ph st => checkInit (elabProgram p) strict ph st s (elabFun p fd)) := by
  intro r events ok
  simp only [checkInit, SwapPreservation.resolvedInOrder_eq] at ok ⊢
  obtain ⟨u, shape, ok⟩ := bind_ok _ _ ok
  have same : checkInitShape s (elabFun p fd) = checkInitShape s fd := rfl
  rw [same, shape]
  obtain ⟨none, noOrigin⟩ := init_shape_result s fd u shape
  exact receiver_body p (elabProgram p) (fieldless_elab p) fd (elabFun p fd) strict .type false _ _ (DeclPreservation.checkSignature_eq p fd)
    (checkOrigin_elab p fd) rfl none none noOrigin noOrigin rfl quiet quiet' blocks (init_receiver p fd selfOut fresh) r events ok

/-- The flow results of an initializer carry over likewise. -/
theorem init_flow (p : Program) (strict : Bool) (s : Name) (fd : FunDecl)
    (selfOut : ∀ prm ∈ fd.params, prm.name = "self" → prm.conv = .out)
    (fresh : Place.var "self" ∉ declaredBlock fd.body)
    (quiet : exitOutside fd.body = none) (quiet' : exitOutside (elabFun p fd).body = none)
    (blocks : ReceiverBlocks p (elabProgram p) fd (elabFun p fd) (initial p fd strict .flow .ends false (resolvedInOrder p))
      (KeepsUnowned (initOwned p fd))) :
    FlowResults (fun ph st => checkInit p strict ph st s fd)
      (fun ph st => checkInit (elabProgram p) strict ph st s (elabFun p fd)) := by
  rintro ⟨⟨r, events⟩, ok⟩
  simp only [checkInit, SwapPreservation.resolvedInOrder_eq] at ok ⊢
  obtain ⟨u, shape, ok⟩ := bind_ok _ _ ok
  have same : checkInitShape s (elabFun p fd) = checkInitShape s fd := rfl
  rw [same, shape]
  obtain ⟨none, noOrigin⟩ := init_shape_result s fd u shape
  obtain ⟨emitted, low⟩ := receiver_body p (elabProgram p) (fieldless_elab p) fd (elabFun p fd) strict .flow false _ _ (DeclPreservation.checkSignature_eq p fd)
    (checkOrigin_elab p fd) rfl none none noOrigin noOrigin rfl quiet quiet' blocks (init_receiver p fd selfOut fresh) r events ok
  exact ⟨(r, emitted), low⟩

/-- A receiver relation for destructors: the elaborated receiver ends
destroyed field by field. It holds for every destructor that keeps `self`
in place, but not for one that moves `self` out whole, so the destructor
results take any relation that carries the tests of a return over. -/
def FieldwiseEnd (_v w : VarState) : Prop := ∃ ds, Fieldwise w ds

/-- A receiver destroyed field by field passes the destructor's tests of a
return, whatever the source's receiver was. -/
theorem deinit_receiver (p : Program) (v w : VarState) (_named : v.name = "self") (fieldwise : FieldwiseEnd v w)
    (_pass : ExitBinding p v) : ExitBinding (elabProgram p) w := by
  obtain ⟨ds, fw⟩ := fieldwise
  refine ⟨fun param => ?_, fun _ => fieldwise_end _ w ds fw⟩
  rw [fw.dying] at param
  cases param

/-- The type results of a destructor carry over, given the statement
simulation of its block and a relation between the two receivers that
carries the destructor's tests of a return over. -/
theorem deinit_types (p : Program) (strict : Bool) (sd : StructDecl) (b : List Stmt)
    (Receiver : VarState → VarState → Prop)
    (receiver : ∀ v w, v.name = "self" → Receiver v w → ExitBinding p v → ExitBinding (elabProgram p) w)
    (quiet : exitOutside b = none) (quiet' : exitOutside (elabDeinit p sd b) = none)
    (blocks : ReceiverBlocks p (elabProgram p) (deinitDecl sd.name b) (deinitDecl sd.name (elabDeinit p sd b))
      (initial p (deinitDecl sd.name b) strict .type .ends false (resolvedInOrder p)) Receiver) :
    TypeResults (fun ph st => checkBody p strict ph st (deinitDecl sd.name b))
      (fun ph st => checkBody (elabProgram p) strict ph st (deinitDecl sd.name (elabDeinit p sd b))) := by
  simp only [SwapPreservation.resolvedInOrder_eq]
  exact receiver_body p (elabProgram p) (fieldless_elab p) (deinitDecl sd.name b) (deinitDecl sd.name (elabDeinit p sd b)) strict .type false
    _ Receiver (checkSignature_deinit p sd.name b _) (fun _ => rfl) rfl rfl rfl rfl rfl rfl quiet quiet' blocks receiver

/-- The flow results of a destructor carry over likewise. -/
theorem deinit_flow (p : Program) (strict : Bool) (sd : StructDecl) (b : List Stmt)
    (Receiver : VarState → VarState → Prop)
    (receiver : ∀ v w, v.name = "self" → Receiver v w → ExitBinding p v → ExitBinding (elabProgram p) w)
    (quiet : exitOutside b = none) (quiet' : exitOutside (elabDeinit p sd b) = none)
    (blocks : ReceiverBlocks p (elabProgram p) (deinitDecl sd.name b) (deinitDecl sd.name (elabDeinit p sd b))
      (initial p (deinitDecl sd.name b) strict .flow .ends false (resolvedInOrder p)) Receiver) :
    FlowResults (fun ph st => checkBody p strict ph st (deinitDecl sd.name b))
      (fun ph st => checkBody (elabProgram p) strict ph st (deinitDecl sd.name (elabDeinit p sd b))) := by
  rintro ⟨⟨r, events⟩, ok⟩
  simp only [SwapPreservation.resolvedInOrder_eq] at ok ⊢
  obtain ⟨emitted, low⟩ := receiver_body p (elabProgram p) (fieldless_elab p) (deinitDecl sd.name b)
    (deinitDecl sd.name (elabDeinit p sd b)) strict .flow false _ Receiver
    (checkSignature_deinit p sd.name b _) (fun _ => rfl) rfl rfl rfl rfl rfl rfl quiet quiet' blocks receiver r events ok
  exact ⟨(r, emitted), low⟩

end MojoGrimoire.Check.ReceiverPreservation
