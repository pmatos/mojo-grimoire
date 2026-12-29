import MojoGrimoire.Check.Quick.OriginBatch

/-!
A named argument passed by `read` or `ref` normally looks up its variable
three times, for the parameter, the place type and the read. The table
for the surrounding calls gives all three when the variable is whole.
-/

namespace MojoGrimoire.Check.Probe

open MojoGrimoire.Core

def readBinding (ns : Names) (prog : Program) (f x : Name) : CheckM Ty := do
  if let some v ← ns.lookup x then
    if readsWhole v then return v.ty
  readPassed prog f (.var x)

theorem readBinding_eq (ns : Names) (prog : Program) (f x : Name) :
    readBinding ns prog f x = readPassed prog f (.var x) := by
  rw [readBinding, Names.lookup_eq]
  funext s
  have found : findVar x s = .ok (s.vars.find? (·.name == x), s) := rfl
  simp only [bind, StateT.bind, found, Except.bind]
  cases h : s.vars.find? (·.name == x) with
  | none => rfl
  | some v =>
    dsimp only
    split
    · rename_i whole
      have read := requireReadable_whole prog (.var x) s (by
        change (s.vars.find? (·.name == x)).any readsWhole = true
        rw [h]; exact whole)
      have ty : placeTy prog (.var x) s = .ok (v.ty, s) := by
        simp only [placeTy, lookup, bind, StateT.bind, found, h, Except.bind]
        rfl
      have ptr := (Bool.and_eq_true_iff.mp whole).2
      simp only [readPassed, readPlace, bind, StateT.bind, ty, Except.bind, ptr, ↓reduceIte, read]
    · rfl

def checkLeaf (ns : Names) (prog : Program) (fit : Fit) (f : Name) (prm : Param)
    (load : ArgLoad) (e : Expr) (rest : Option (CheckError → CheckM Unit)) :
    CheckM (List Place × Nat) :=
  match prm.conv, e with
  | .ref, .place (.var x) => do
    let p := Place.var x
    elementOwn f load rest (checkIndices prog p (← lateLane prog prm p))
    deferMatch? rest (discard (typeArg prog (.place p))) do
      expectBound prog fit prm.ty (← shownAs prog prm.ty (← readBinding ns prog f x) p)
      pure ([p], ← mark)
  | .read, .place (.var x) => do
    let p := Place.var x
    elementOwn f load rest (checkIndices prog p (← lateLane prog prm p))
    deferMatch? rest (discard (typeArg prog (.place p))) do
      expectArg fit prm.ty (← readBinding ns prog f x)
      if literalOnly f prm then discard (staticArg f prm (← placeTy prog p))
      pure (← lateLocs prog (.place p), ← mark)
  | _, _ => checkArg prog fit f prm load e rest

theorem checkLeaf_eq (ns : Names) (prog : Program) (fit : Fit) (f : Name) (prm : Param)
    (load : ArgLoad) (e : Expr) (rest : Option (CheckError → CheckM Unit)) :
    checkLeaf ns prog fit f prm load e rest = checkArg prog fit f prm load e rest := by
  unfold checkLeaf
  split
  · rename_i x h
    simp only [readBinding_eq, checkArg, passPlaceArg, h, passPlace, bind_assoc]
    rfl
  · rename_i x h
    simp only [readBinding_eq, checkArg, passPlaceArg, h, passPlace, bind_assoc]
    rfl
  · rfl

end MojoGrimoire.Check.Probe
