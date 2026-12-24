import MojoGrimoireProofs.Soundness.StructRead
import MojoGrimoireProofs.Soundness.ScalarOrder
import MojoGrimoireProofs.Soundness.ScalarBind

/-!
What a call does with the temporaries it made for its arguments once its
function returns. A construction passed to a `read` parameter of a struct
type is a temporary, in a cell of its own, which the function borrows and
leaves whole. Once the function returns, the call destroys each
temporary, the last made first: each cell then holds its blank, and no
other cell changes. The temporaries are in distinct cells, so each is
still whole when its turn comes.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- The cell of the temporary that the value `x` a call made names among
the arguments `as`, when it is one. -/
def madeLoc (as : List Arg) : Made → Option Nat
  | .arg i => match as[i]? with
    | some (.temp r) => some r.loc
    | _ => none
  | .hidden _ => none

/-- Each of the values `made` that a call made is a temporary among its
arguments `as`, at the root of its cell, which holds a whole value. -/
def TempsWhole (prog : Program) (as : List Arg) (store : Array Value) (made : List Made) : Prop :=
  ∀ x ∈ made, ∃ i r, x = .arg i ∧ as[i]? = some (.temp r) ∧ r.path = [] ∧
    ∃ w t, store[r.loc]? = some w ∧ WholeValue prog t w

/-- Destroying the temporaries `made`, in order, in distinct cells that
each hold a whole value, in a program with no destructor, leaves the
store of the same size, with every other cell as it was. -/
theorem dropTemps {prog : Program} (noDeinit : NoDeinit prog) (n : Nat) (drop : Place → EvalM Unit)
    (as : List Arg) : ∀ (made : List Made) (t : Machine), TempsWhole prog as t.store made →
      (made.filterMap (madeLoc as)).Nodup →
      Executes (made.forM fun
        | .arg i => match as[i]? with
          | some (.temp r) => destroyRef r (destroy prog n)
          | _ => pure ()
        | .hidden p => drop p) t
        (fun _ store => store.size = t.store.size ∧
          ∀ i, i ∉ made.filterMap (madeLoc as) → store[i]? = t.store[i]?)
  | [], t, _, _ => Executes.pure ⟨rfl, fun _ _ => rfl⟩
  | x :: rest, t, whole, distinct => by
    obtain ⟨i, r, rfl, temp, root, w, ty, slot, hw⟩ := whole x (.head _)
    have locHere : madeLoc as (.arg i) = some r.loc := by simp [madeLoc, temp]
    rw [List.filterMap_cons, locHere] at distinct
    obtain ⟨fresh, restDistinct⟩ := List.nodup_cons.mp distinct
    rw [List.forM]
    simp only [temp]
    obtain ⟨loc, path⟩ := r
    simp only at root
    subst root
    refine (destroyTemp noDeinit slot hw n).bind fun _ s stored => ?_
    have valid : loc < t.store.size := (getElem?_eq_some_iff.mp slot).choose
    have restWhole : TempsWhole prog as s.store rest := by
      intro y mem
      obtain ⟨j, r', eq, temp', root', w', ty', slot', hw'⟩ := whole y (.tail _ mem)
      have yLoc : madeLoc as y = some r'.loc := by simp [eq, madeLoc, temp']
      have ne : r'.loc ≠ loc := fun same =>
        fresh (List.mem_filterMap.mpr ⟨y, mem, by rw [yLoc, same]⟩)
      refine ⟨j, r', eq, temp', root', w', ty', ?_, hw'⟩
      rw [stored]
      exact (Array.getElem?_setIfInBounds_ne (Ne.symm ne)).trans slot'
    refine (dropTemps noDeinit n drop as rest s restWhole restDistinct).weaken fun _ store ⟨size, same⟩ => ?_
    refine ⟨by rw [size, stored]; simp, fun j out => ?_⟩
    have notHere : j ≠ loc := fun h => out (by simp [locHere, h])
    have notRest : j ∉ rest.filterMap (madeLoc as) := fun h => out (by
      simp only [List.filterMap_cons, locHere]
      exact List.mem_cons_of_mem _ h)
    rw [same j notRest, stored]
    exact Array.getElem?_setIfInBounds_ne (Ne.symm notHere)

/-- An evaluated argument that is no operand waiting to fill a temporary:
the call makes a temporary only for an argument it passes as one. -/
def NoPendingTemp (p : Pending) : Prop := ∀ o n, p ≠ .temp o ∧ p ≠ .literal o n

end MojoGrimoire.Soundness
