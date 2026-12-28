import MojoGrimoire.Check.Change
import MojoGrimoire.Core.Quick.Lookup

/-!
Checking the arguments of a call again once every one is evaluated
(`recheckArgs`), when nothing happened to them. A reference may point to one
of many places, and each call that passes it on checks them all, each looked
up among the variables in scope (#305). A place of a variable that is whole
passes when no change was recorded since its argument was checked, so one
table of the variables settles all of them. The theorem lets the compiled code
use `quickRecheckArgs` in place of `recheckArgs`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether every part of the variable `v` may be read, whatever else the
state holds: it owns its value, which is whole and holds no pointer. -/
def readsWhole (v : VarState) : Bool :=
  !(v.access matches .alias .. | .iteratorArray _) && v.uninit.isEmpty && v.moved.isEmpty &&
    v.pieces.isEmpty && !holdsPointer v.ty

/-- Whether each of the places `ls`, with the number of changes recorded once
its argument was checked, is one of a variable that `find` gives whole
(`readsWhole`), and nothing has changed since. -/
def nothingChanged (find : Name → Option VarState) (changes : Nat) (ls : List (List Place × Nat)) : Bool :=
  ls.all fun (ps, k) => changes ≤ k && ps.all fun p => (find (splitPlace p).1).any readsWhole

/-- The variable named `x` that is innermost in `vars`, by their `table` if there is one. -/
def foundIn (vars : List VarState) (table : Option (Std.HashMap Name VarState)) (x : Name) : Option VarState :=
  match table with
  | some t => t[x]?
  | none => vars.find? (·.name == x)

/-- The table of `vars` for a search of `n` names, when making one costs less
than going through the variables for each. It is a value that the search is
given, and not a part of it, so that it is made once. -/
def tableFor (vars : List VarState) (n : Nat) : Option (Std.HashMap Name VarState) :=
  if n ≤ 8 then none else some (firstNamed (·.name) vars)

theorem foundIn_tableFor (vars : List VarState) (n : Nat) :
    foundIn vars (tableFor vars n) = fun x => vars.find? (·.name == x) := by
  funext x
  unfold tableFor
  split
  · rfl
  · exact firstNamed_eq _ vars x

/-- `recheckArgs`, which looks at each place only if something may have
happened to one. -/
def quickRecheckArgs (prog : Program) (args : List Expr) (ls : List (List Place × Nat)) : CheckM Unit := fun s =>
  let table := tableFor s.vars (ls.foldl (fun n l => n + l.1.length) 0)
  if nothingChanged (foundIn s.vars table) s.changes.length ls then
    recheckLiterals prog args (ls.map (·.2)) s
  else recheckArgs prog args ls s

/-- A place of a variable that is whole may be read. -/
theorem requireReadable_whole (prog : Program) (p : Place) (s : State)
    (h : (s.vars.find? (·.name == (splitPlace p).1)).any readsWhole = true) :
    requireReadable prog p s = .ok ((), s) := by
  cases found : s.vars.find? (·.name == (splitPlace p).1) with
  | none => simp [found] at h
  | some v =>
    simp only [found, Option.any_some, readsWhole, Bool.and_eq_true, List.isEmpty_iff,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨access, uninit⟩, moved⟩, pieces⟩, holds⟩ := h
    have looked : lookup (splitPlace p).1 s = .ok (v, s) := by
      simp only [lookup, findVar, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, StateT.pure, Except.pure, Except.bind, found]
    have init : requireInit v p s = .ok ((), s) := by
      simp [requireInit, initialized, uninit, moved, pieces]
      rfl
    have pointers : (requirePointers v p) s = .ok ((), s) := by
      simp only [requirePointers, holds, Bool.false_eq_true, ↓reduceIte]
      rfl
    unfold requireReadable
    simp only [bind, StateT.bind, looked, Except.bind]
    cases kind : v.access <;> simp only [kind, Bool.true_eq_false] at access <;>
      simp only [StateT.bind, bind, init, Except.bind, pointers]

/-- A place is unchanged when no change was recorded since it was checked. -/
theorem requireUnchanged_none (prog : Program) (p : Place) {k : Nat} (s : State)
    (h : s.changes.length ≤ k) : requireUnchanged prog p k s = .ok ((), s) := by
  have none : s.changes.drop k = [] := by simp [ChangeLog.drop, Nat.sub_eq_zero_of_le h]
  simp only [requireUnchanged, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, Except.pure, Except.bind, none, List.isEmpty_nil, ↓reduceIte]
  rfl

/-- A check of each element of a list that passes for all of them, and keeps the
state, passes for the list. -/
theorem forM_passes {α : Type} (check : α → CheckM Unit) (xs : List α) (s : State)
    (h : ∀ x ∈ xs, check x s = .ok ((), s)) : xs.forM check s = .ok ((), s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forM_eq_forM, List.forM_cons, bind, StateT.bind, h x (.head _), Except.bind]
    exact ih fun y hy => h y (.tail _ hy)

theorem recheckLocs_nothingChanged (prog : Program) (ls : List (List Place × Nat)) (s : State)
    (h : nothingChanged (fun x => s.vars.find? (·.name == x)) s.changes.length ls = true) :
    recheckLocs prog ls s = .ok ((), s) := by
  refine forM_passes _ ls s fun (ps, k) mem => forM_passes _ ps s fun p hp => ?_
  have ⟨since, whole⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ mem)
  simp only [bind, StateT.bind, requireReadable_whole prog p s (List.all_eq_true.mp whole p hp), Except.bind]
  exact requireUnchanged_none prog p s (of_decide_eq_true since)

@[csimp] theorem recheckArgs_eq_quick : recheckArgs = quickRecheckArgs := by
  funext prog args ls s
  unfold quickRecheckArgs
  dsimp only
  split
  · next h =>
    rw [foundIn_tableFor] at h
    simp only [recheckArgs, bind, StateT.bind, recheckLocs_nothingChanged prog ls s h, Except.bind]
  · rfl

end MojoGrimoire.Check
