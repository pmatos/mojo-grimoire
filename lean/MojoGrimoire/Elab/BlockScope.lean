import MojoGrimoire.Elab.BlockTable
import MojoGrimoire.Core.Equality

/-!
Reference origins and their lookup in a lexical scope. A cache holds
only certified first bindings. Each component may be refreshed separately
when a declaration changes just one of the lists.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core

/-- A step from a place to a part of it that another parameter, a local
variable or a returned reference can name. An element of an array is none. -/
inductive OriginStep where
  | element | field (name : Name)
  deriving DecidableEq

/-- An origin of a reference: the place that the reference points to or into,
and the steps that the program writes to get there, the last one first. The
steps tell an element of a list from one of an array, which the types on that
path cannot (`compareOrigins`). A call may return a reference to any part of
the places that its origin names, so such an origin is `whole`: a part of the
reference may lie anywhere in the place, and its place is the place itself,
so in `self.whole().n` it is `self`, with the steps `.field n` all the same
(#1589). -/
structure Origin where
  place : Place
  steps : List OriginStep
  whole : Bool := false
  deriving BEq

namespace BlockTable

local instance : DecidableEq Place := fun a b => decidable_of_iff _ (Place.beq_iff a b)

def sameOrigin (a b : Origin) : Decidable (a = b) := by
  cases a; cases b
  simp only [Origin.mk.injEq]
  exact inferInstance

local instance : DecidableEq Origin := sameOrigin

/-- After an extension, the old list is shared with the tail. It cannot
also be the whole list, even if every declaration has the same name. -/
def compareLists {α : Type} [DecidableEq α] (xs ys : Entries α)
    (tailEq : DecidableEq (Entries α)) : Decidable (xs = ys) :=
  match ys with
  | [] => inferInstanceAs (Decidable (xs = []))
  | e :: rest =>
    match tailEq xs rest with
    | isTrue h => isFalse (fun eq => by
        have bad := congrArg List.length (h.symm.trans eq)
        simp at bad)
    | isFalse _ => inferInstanceAs (Decidable (xs = e :: rest))

def sameAliases (xs ys : Entries (List Place)) : Decidable (xs = ys) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) xs ys fun _ =>
    compareLists xs ys fun a b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

def sameBinds (xs ys : Entries (List Origin)) : Decidable (xs = ys) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) xs ys fun _ =>
    compareLists xs ys fun a b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

def sameTargets (xs ys : Entries Place) : Decidable (xs = ys) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) xs ys fun _ =>
    compareLists xs ys fun a b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

def sameTypes (xs ys : Entries Ty) : Decidable (xs = ys) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) xs ys fun _ =>
    compareLists xs ys fun a b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

structure Scope where
  aliases : Cache (List Place) := Squash.mk none
  binds : Cache (List Origin) := Squash.mk none
  targets : Cache Place := Squash.mk none
  types : Cache Ty := Squash.mk none

instance : Subsingleton Scope where
  allEq a b := by
    cases a; cases b
    congr 1 <;> exact Subsingleton.elim _ _

end BlockTable
end MojoGrimoire.Elab
