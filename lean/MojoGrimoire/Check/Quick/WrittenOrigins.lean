import MojoGrimoire.Check.Quick.BatchOrigins

/-!
When a call's result is passed by value, its late read uses origins as
written, before resolving aliases. Keep these separate from the resolved
origins. Accumulate them as a batch too, so just the last read materializes
the places of a chain.
-/

namespace MojoGrimoire.Check.Probe

open MojoGrimoire.Core

mutual
def written (ns : Names) (prog : Program) : Expr → CheckM (Batch ns)
  | .call f args => do
    if (← ns.lookup f).isSome then return batch ns []
    match callSig prog f with
    | .ok ⟨_, params, _, some os, _⟩ => writtenArgs ns prog os params args
    | _ => pure (batch ns [])
  | e => project (batch ns) (originPlaces prog e)

def writtenArgs (ns : Names) (prog : Program) (os : List OriginPart) :
    List Param → List Expr → CheckM (Batch ns)
  | prm :: prms, a :: args => do
    let rest ← writtenArgs ns prog os prms args
    if !(originRoots os).contains prm.name then
      return (batch ns (openedPlaces prog os prm a (← get).vars).1).join rest
    let ps ← if prm.conv == .owned then
        match a with
        | .transfer p => pure (batch ns [p])
        | _ => pure (batch ns [])
      else match a with
        | .transfer p => do if ← intElemBool prog p then pure (batch ns []) else pure (batch ns [p])
        | _ => written ns prog a
    pure ((ps.parts os prm.name).join rest)
  | _, _ => pure (batch ns [])
end

mutual
theorem written_eq (ns : Names) (prog : Program) (e : Expr) :
    project Batch.list (written ns prog e) = originPlaces prog e := by
  cases e with
  | call f args =>
    rw [written, originPlaces, Names.lookup_eq, project_bind]
    congr 1
    funext v
    split
    · simp only [project_pure, list_batch]
    · cases callSig prog f with
      | error => simp only [project_pure, list_batch]
      | ok sig =>
        rcases sig with ⟨_,ps,_,_ | os,_⟩
        · simp only [project_pure, list_batch]
        · exact writtenArgs_eq ns prog os ps args
  | _ =>
    simp only [written]
    exact project_id _ _ (list_batch ns) _

theorem writtenArgs_eq (ns : Names) (prog : Program) (os : List OriginPart)
    (ps : List Param) (es : List Expr) :
    project Batch.list (writtenArgs ns prog os ps es) = argPlaces prog os ps es := by
  match ps, es with
  | [], _ | _ :: _, [] => simp only [writtenArgs, argPlaces, project_pure, list_batch]
  | prm :: prms, a :: args =>
    rw [writtenArgs, argPlaces, ← writtenArgs_eq ns prog os prms args, project_then, project_bind]
    congr 1
    funext tail
    split
    · simp only [project_bind, project_pure, Batch.join_list, list_batch]
    · have h := written_eq ns prog a
      cases a <;>
        simp only [← h, project_if, pure_bind, project_bind, project_then, project_pure,
          Batch.join_list, Batch.parts_list, list_batch]
end

def readLate (ns : Names) (prog : Program) : Expr → CheckM (List Place)
  | e@(.call f _) => if lateGetter prog f then lateLocs prog e
    else do viewedLocs prog e (← project Batch.list (written ns prog e))
  | e => lateLocs prog e

theorem readLate_eq (ns : Names) (prog : Program) (e : Expr) :
    readLate ns prog e = lateLocs prog e := by
  unfold readLate
  split
  · split
    · rfl
    · rename_i h
      rw [lateLocs, ite_eq_right h, written_eq]
      rfl
  · rfl

end MojoGrimoire.Check.Probe
