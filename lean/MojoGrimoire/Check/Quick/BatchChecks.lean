import MojoGrimoire.Check.Quick.ReadOnlyArgs

/-!
Run the ordinary call protocol with batched marks and a deferred
exclusivity check. Each equality projects the marks back to lists before
comparing the complete action, including errors and state.
-/

namespace MojoGrimoire.Check.Probe

open MojoGrimoire.Core

variable {ns : Names}

def stamp (ns : Names) (l : List Place × Nat) : Stamp ns := (batch ns l.1, l.2)

theorem unpack_stamp (ns : Names) (l : List Place × Nat) : unpack (stamp ns l) = l := by
  simp [unpack, stamp, list_batch]

/-- An assigned literal performs its drops and leaves no places. -/
def retain (prog : Program) (load : ArgLoad) (e : Expr) (l : Stamp ns) : CheckM (Stamp ns) := do
  if load matches .assigned then
    checkArgLiteralDrops prog e
    pure (batch ns [], l.2)
  else pure l

theorem retain_eq (prog : Program) (load : ArgLoad) (e : Expr) (l : Stamp ns) :
    project unpack (retain prog load e l) = argLocs prog load e (unpack l) := by
  cases load <;> simp only [project, retain, argLocs, Bool.false_eq_true, ↓reduceIte,
    bind_assoc, pure_bind, unpack, list_batch]

/-- A call returning a reference may add the locations of pointers to the
places it passes on. A getter read late and a view keep their own rules. -/
def passed (prog : Program) (e : Expr) (b : Batch ns) (late : Bool) : CheckM (Batch ns) :=
  if late && getterCall prog e then project (batch ns) (lateLocs prog e)
  else match e with
  | .call f (.place p :: _) => do
    let ps := b.join (batch ns (← pointedLocs prog e))
    pure (if stringOp f matches some (.view _) then (batch ns [.index p (.int 0)]).join ps else ps)
  | .call .. => do pure (b.join (batch ns (← pointedLocs prog e)))
  | _ => project (batch ns) (viewedLocs prog e b.list)

theorem passed_eq (prog : Program) (e : Expr) (b : Batch ns) (late : Bool) :
    project Batch.list (passed prog e b late) = passedLocs prog e b.list late := by
  unfold passed passedLocs
  split
  · exact project_id _ _ (list_batch ns) _
  · split
    · simp only [project, viewedLocs, bind_assoc, pure_bind]
      congr 1
      funext ps
      split <;> simp_all [Batch.join_list, list_batch]
    · rename_i es noPlace _
      cases es with
      | nil => simp only [project, viewedLocs, bind_assoc, pure_bind, Batch.join_list, list_batch]
      | cons e es =>
        cases e with
        | place p => exact absurd rfl (noPlace p es)
        | _ => simp only [project, viewedLocs, bind_assoc, pure_bind, Batch.join_list, list_batch]
    · exact project_id _ _ (list_batch ns) _

def finishBatch (prog : Program) (asRef late : Bool) (callee : Name) (sig : Signature)
    (args : List Expr) (marks : Stamps ns) (changed : CheckM (List Place)) : CheckM Ty := do
  checkCallee prog (match calleeStruct prog callee with
    | some sd => sd.init
    | none => findCallee prog callee) (lateGetter prog callee)
  let pending := pendingArgs callee args
  let loaded ← loadedArgs prog callee sig.params pending
  let order := callLoadOrder prog callee sig.params
  prepareArgs prog sig.params args
  recheck prog loaded marks
  unless late && lateGetter prog callee do
    let _ ← finishGetterLoads prog loaded order .noneType
    pending.forM (checkArgLiteralDrops prog)
  let taken ← takePlaces prog late callee (takenArgs sig.params pending)
  leaveEdge
  recordCall prog late callee loaded order ((← changed) ++ (← reachedByCall prog callee sig.params args)) taken
  writeBack prog sig.params args marks
  unless late && lateGetter prog callee do backDrops prog sig.params args
  instCall prog callee
  refResult prog asRef sig args

theorem finishBatch_eq (prog : Program) (r l : Bool) (f : Name) (sig : Signature)
    (args : List Expr) (ks : Stamps ns) (changed : CheckM (List Place)) :
    finishBatch prog r l f sig args ks changed =
      finishCallWith prog r l f sig args (unpackAll ks) changed := by
  simp only [finishBatch, recheck_eq, writeBack_eq, finishCallWith]
  rfl

def invoke (prog : Program) (f : Name) (sig : Signature) (n : Nat)
    (typing : CheckM Unit) (test : CheckM (CheckM Unit))
    (check : Fit → CheckM (Stamps ns))
    (finish : Stamps ns → CheckM Ty) : CheckM Ty := do
  let op := stringOp f
  -- The conditions of an operation on vectors come after its arguments.
  let finish := fun marks => do
    (vectorFault f).forM instThrow
    finish marks
  let fit := if (calleeStruct prog f).isSome then Fit.init (.struct (calleeName f))
    else if f == fromAddress then .init .unknown
    else boundFit prog f sig.params (textFit f)
  let exclusive ← if (pickArg? f).isSome then pure (pure ()) else test
  if !(calleeTurns f).1.isEmpty && (← get).phase == .type then
    let s ← get
    typing
    set s
  let mismatch := lateResolution prog (← get).resolved f <|> arityMisfit fit f sig.params.length n
  operation (do rejectMisfit mismatch typing; let ks ← check fit; exclusive; pure ks)
    fun marks => do
      if let some op := op then checkRaises (op.raises (stringLiteralCall f))
      finish marks

theorem invoke_eq (prog : Program) (f : Name) (sig : Signature) (args : List Expr)
    (typing : CheckM Unit) (shared : CheckM (List PassedLoc)) (check : Fit → CheckM (Stamps ns))
    (finish : List (List Place × Nat) → CheckM Ty) :
    invoke prog f sig args.length typing
      (conflicts ns (calleeName f) sig.params args shared (locationArgs prog sig.params args))
      check (fun ks => finish (unpackAll ks)) =
    checkInvocation prog f sig args.length typing
      (do pure ((← shared) ++ (← locationArgs prog sig.params args)))
      (fun fit => project unpackAll (check fit)) finish := by
  rw [conflicts_eq]
  unfold invoke checkInvocation
  by_cases pick : (pickArg? f).isSome <;>
    simp only [pick, Bool.false_eq_true, ↓reduceIte, callOrder, operation, project, bind_assoc,
      pure_bind, ← bind_pure_comp, checkExclusive, checkExclusive.go, List.findSome?_nil] <;> rfl

end MojoGrimoire.Check.Probe
