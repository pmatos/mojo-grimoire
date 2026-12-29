import MojoGrimoire.Check.Quick.BatchOrigins

/-!
Argument checking with shared places. Only a diagnostic that needs a
place, a change to the scope, or a rule that examines the individual
places needs to force a batch.
-/

namespace MojoGrimoire.Check.Probe

open MojoGrimoire.Core

variable {ns : Names}

/-- A successful reference argument keeps its batch until the call. -/
def passLocated (prog : Program) (e : Expr) (late : Bool) (x : CheckM (LocatedBatch ns))
    (check : Thunk (List Place) → Bool → CheckM Unit) (value : CheckM (List Place × Nat)) :
    CheckM (Stamp ns) := do
  match ← x with
  | some (os, mq) =>
    check (.mk fun _ => os.list) mq
    pure (← passed prog e os late, ← mark)
  | none => project (stamp ns) value

theorem passLocated_eq (prog : Program) (e : Expr) (late : Bool) (x : CheckM (LocatedBatch ns))
    (check : Thunk (List Place) → Bool → CheckM Unit) (value : CheckM (List Place × Nat)) :
    project unpack (passLocated prog e late x check value) = (do
      match ← project expand x with
      | some (os, mq) =>
        check (.mk fun _ => os) mq
        pure (← passedLocs prog e os late, ← mark)
      | none => value) := by
  rw [passLocated, project_bind, project_then]
  congr 1
  funext r
  rcases r with _ | ⟨os,mq⟩
  · exact project_id _ _ (unpack_stamp ns) _
  · dsimp only [expand]
    rw [← passed_eq]
    simp only [project, bind_assoc, pure_bind, unpack]

theorem discard_project {α β : Type} (f : α → β) (x : CheckM α) :
    discard (project f x) = discard x := by
  simp only [discard, map_const, Function.comp_def, project, ← bind_pure_comp, bind_assoc, pure_bind, Function.const]

theorem misfit_project (typing : CheckM Unit) (next : CheckM (Stamps ns)) :
    misfitRest typing (project unpackAll next) = misfitRest typing next := by
  funext err
  simp only [misfitRest, discard_project]

def runCons (prog : Program) (e : Expr) (load : ArgLoad) (x : CheckM (Stamp ns))
    (next : CheckM (Stamps ns)) : CheckM (Stamps ns) := do
  let l ← x
  let l ← retain prog load e l
  pure (l :: (← next))

theorem runCons_eq (prog : Program) (e : Expr) (load : ArgLoad) (x : CheckM (Stamp ns))
    (next : CheckM (Stamps ns)) :
    project unpackAll (runCons prog e load x next) = (do
      let l ← project unpack x
      let l ← argLocs prog load e l
      pure (l :: (← project unpackAll next))) := by
  simp only [runCons, project_bind, project_then, ← retain_eq, project_pure,
    unpackAll, List.map_cons]

/-- Resolve and reject a hidden name using the scope of the call tree. -/
def resolve (ns : Names) (prog : Program) (f : Name) (recv : CheckM Unit := pure ()) : CheckM Unit := do
  if let some (s, _, _) := calleeMethod f then
    unless (heldParts s).2.isEmpty do rejectOriginNames prog (.struct s)
  if resolvedEarly f && (← ns.lookup f).isNone then
    if let .error err := (← get).resolved.callee prog f then
      (if subscriptCallee f then inTypePhase recv else pure ()) >>= fun _ => throw err

theorem resolve_eq (ns : Names) (prog : Program) (f : Name) (recv : CheckM Unit) :
    resolve ns prog f recv = resolveCallee prog f recv := by
  simp only [resolve, Names.lookup_eq, resolveCallee]
  rfl

def rejectHidden (ns : Names) (prog : Program) (f : Name) (typing : CheckM Unit) : CheckM Unit := do
  rejectMisfit (lacks prog "__call__" ((← ns.lookup f).map (·.ty))) typing

theorem rejectHidden_eq (ns : Names) (prog : Program) (f : Name) (typing : CheckM Unit) :
    rejectHidden ns prog f typing = rejectCalledVar prog f typing := by
  simp only [rejectHidden, Names.lookup_eq, rejectCalledVar]

/-- A branch in an argument check determines which action supplies the mark. -/
theorem branch_bind {α β : Type} (c : Prop) [Decidable c] (x y : CheckM α) (k : α → CheckM β) :
    ((if c then x else y) >>= k) = (if c then x >>= k else y >>= k) := by
  split <;> rfl

end MojoGrimoire.Check.Probe
