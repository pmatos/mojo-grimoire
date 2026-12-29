import MojoGrimoire.Check.Quick.BatchChecks

/-!
Projecting the saved locations recovers the ordinary origin rule. A
projection distributes through each check, so a failed check need not
construct the places that its caller would have seen on success.
-/

namespace MojoGrimoire.Check.Probe

open MojoGrimoire.Core

variable {ns : Names} {α β γ : Type}

theorem project_bind (f : β → γ) (x : CheckM α) (k : α → CheckM β) :
    project f (x >>= k) = (x >>= fun a => project f (k a)) := by
  simp only [project, bind_assoc]

theorem project_pure (f : α → β) (a : α) : project f (pure a) = pure (f a) := by
  simp only [project, pure_bind]

theorem project_if (f : α → β) (c : Prop) [Decidable c] (x y : CheckM α) :
    project f (if c then x else y) = if c then project f x else project f y := by
  split <;> rfl

theorem project_then (f : α → β) (x : CheckM α) (k : β → CheckM γ) :
    (project f x >>= k) = (x >>= fun a => k (f a)) := by
  simp only [project, bind_assoc, pure_bind]

/-- Prepend the places of one argument to those of the remaining arguments. -/
def prepend (prog : Program) (e : Expr) (b : Bool) (os : List OriginPart) (prm : Param)
    (loc rest : CheckM (LocatedBatch ns)) : CheckM (LocatedBatch ns) := do
  let some (tail, m) ← rest | pure none
  let named := (originRoots os).contains prm.name
  if named && prm.conv == .owned then
    let vars := (← get).vars
    let ps := match e with
      | .transfer q => namedParts os prm.name (resolvePlace vars q)
      | _ => []
    pure (some ((batch ns ps).join tail, m))
  else if named then
    let borrow := do
      let some (qs, mq) ← loc | pure (if b then none else some (tail, false))
      pure (some ((qs.parts os prm.name).join tail, m && passOnAs os prm mq))
    if let some q := placeOf e then
      if ← intElemBool prog q then pure (some (tail, false)) else borrow
    else borrow
  else
    let (ps, mp) := openedPlaces prog os prm e (← get).vars
    pure (some ((batch ns ps).join tail, m && mp))

theorem prepend_eq (prog : Program) (e : Expr) (es : List Expr) (b : Bool)
    (os : List OriginPart) (p : Param) (ps : List Param)
    (loc rest : CheckM (LocatedBatch ns))
    (hl : project expand loc = locOfAs prog b e passedMutable)
    (hr : project expand rest = originsOf prog b os ps es passedMutable) :
    project expand (prepend prog e b os p loc rest) =
      originsOf prog b os (p :: ps) (e :: es) passedMutable := by
  rw [originsOf, ← hr, ← hl, project_then, prepend, project_bind]
  congr 1
  funext a
  rcases a with _ | ⟨tail,m⟩
  · rfl
  · have borrow :
        project expand (do
          let some (qs, mq) ← loc | pure (if b then none else some (tail, false))
          pure (some ((qs.parts os p.name).join tail, m && passOnAs os p mq))) =
        (do
          let some (qs, mq) ← project expand loc | pure (if b then none else some (tail.list, false))
          pure (some (namedParts os p.name qs ++ tail.list, m && passOnAs os p mq))) := by
      rw [project_then, project_bind]
      congr 1
      funext a
      rcases a with _ | ⟨qs,mq⟩
      · cases b <;> simp only [project_pure, expand, Bool.false_eq_true, ↓reduceIte]
      · simp only [project_pure, expand, Batch.join_list, Batch.parts_list]
    dsimp only [expand]
    cases placeOf e <;>
      simp only [expand, project_if, project_bind, project_pure, Batch.join_list, borrow,
        list_batch] <;> cases e <;> rfl

/-- State-preserving name lookups for the callee and the roots of place
operands use the same table as the whole-root certificates. -/
def leaf (ns : Names) (prog : Program) (b : Bool) (e : Expr) : CheckM (LocatedBatch ns) :=
  match e with
  | .place p => do
    let found ← ns.lookup (splitPlace p).1
    let ps := match found with
      | some ⟨_, _, .alias os _ _ _, _, _, _, _, _⟩ => os.map (rebase · p)
      | _ => [p]
    pure (some (batch ns ps, found.any (·.access.canChange) && !throughTransfer p))
  | _ => project (pack ns) (locOfAs prog b e passedMutable)

theorem leaf_eq (ns : Names) (prog : Program) (b : Bool) (e : Expr) :
    project expand (leaf ns prog b e) = locOfAs prog b e passedMutable := by
  unfold leaf
  split
  · simp only [Names.lookup_eq, project_bind, project_pure, expand, list_batch]
    rw [locOfAs]
    rfl
  · exact project_id _ _ (expand_pack ns) _

def called (ns : Names) (prog : Program) (f : Name)
    (origins : List OriginPart → List Param → CheckM (LocatedBatch ns)) :
    CheckM (LocatedBatch ns) := do
  if (← ns.lookup f).isSome then pure (some (batch ns [], false)) else
  match callSig prog f with
  | .ok ⟨_,params,_,some os,_⟩ => origins os params
  | _ => pure none

theorem called_eq (ns : Names) (prog : Program) (f : Name) (es : List Expr) (b : Bool)
    (origins : List OriginPart → List Param → CheckM (LocatedBatch ns))
    (h : ∀ os ps, project expand (origins os ps) = originsOf prog b os ps es passedMutable) :
    project expand (called ns prog f origins) = locOfAs prog b (.call f es) passedMutable := by
  rw [locOfAs, called, Names.lookup_eq, project_bind]
  congr 1
  funext v
  split
  · simp only [project_pure, expand, list_batch]
  · cases callSig prog f with
    | error => rfl
    | ok sig =>
      rcases sig with ⟨_,ps,_,_ | os,_⟩
      · rfl
      · exact h os ps

end MojoGrimoire.Check.Probe
