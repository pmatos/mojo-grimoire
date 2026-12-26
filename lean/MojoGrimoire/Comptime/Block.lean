import MojoGrimoire.Comptime.Statement

/-!
The statements of a block, one after the other, with their compile-time code
replaced by what it stands for, and what is still computed after a
`return` in the chosen branch of a `comptime if`
(`tests/sweep/comptime/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What a run computes at compile time in the statements `ss`, which follow a
`return` in the chosen branch of a `comptime if`: the claims, the
conditions with what they choose, and the values of compile-time code. -/
def computeRest (r : Reader) : Nat → Scope → List Stmt → M Unit
  | 0, _, _ => pure ()
  | _, _, [] => pure ()
  | n + 1, sc, s :: rest => do
    let values : M Unit := do
      for (given, e) in valuesIn (lateValues s) do
        let value : M Unit := do
          if given then let _ ← r.meaning { sc with static := true } .unknown e else let _ ← r.expr sc e
        match value.run (← get) with
        | .ok (_, st) => set st
        | .error (.rejected e) => throw (.rejected e)
        -- One that a pattern takes from another case has no value to compute.
        | .error _ => pure ()
    let sc ← match s with
      | .expr (.call "$ctassert" _) => pure (← stmtStep r sc s).scope
      | .ifElse (.call "$at" [_, .call "$ctif" [c]]) a b => do
        computeRest r n sc (if ← truth r sc c then a else b)
        pure sc
      | .ifElse (.call "$def" _) .. => pure sc
      | .whileLoop (.call "$ctfor" [source]) _ => do
        let _ ← visited r sc source
        pure sc
      | .ifElse c a b => do
        values
        let known := (plainNorm (numberOf c).2).truth?
        unless known == some false do computeRest r n sc a
        unless known == some true do computeRest r n sc b
        pure sc
      | .whileLoop c body => do
        values
        unless (plainNorm (numberOf c).2).truth? == some false do computeRest r n sc body
        pure sc
      | .decl x _ _ => do
        if (constName? x).isSome then pure (← stmtStep r sc s).scope else
        values
        pure (sc.dynamics [x])
      | .refDecl x _ => do
        values
        pure (sc.dynamics [x])
      | _ => do
        values
        pure sc
    unless ends 100 [s] do computeRest r n sc rest

/-- One step of the reading of a block. -/
def blockStep (r : Reader) : Scope → List Stmt → M (List Stmt)
  | _, [] => pure []
  | sc, s :: rest => do
    if let some chain ← matchOfType? r sc s then return ← r.block sc (chain ++ rest)
    refuseMisfit r sc s
    let (read, places) ← withPlaces (keeping sc (withMembers r (stmtStep r) { sc with next := rest ++ sc.next } s))
    let read := { read with out := (← boundMarks r sc s) ++ places ++ read.out }
    if read.goesOn then return read.out ++ (← blockStep r { read.scope with next := sc.next } rest)
    if s matches .ifElse (.call "$at" [_, .call "$ctif" _]) .. then computeRest r 10000 read.scope rest
    pure read.out

end MojoGrimoire.Comptime
