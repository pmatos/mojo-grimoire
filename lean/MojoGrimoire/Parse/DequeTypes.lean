import MojoGrimoire.Parse.BitSetSource
import MojoGrimoire.Parse.DequeSource
import MojoGrimoire.Parse.HeapSource
import MojoGrimoire.Parse.LinkedListSource
import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.HashTypes

/-!
The declarations of the types of deques, linked lists, heaps and sets of small
numbers (#2061), from their texts. A deque or a linked list has the methods
that copy, compare or write its elements only when they can be copied,
compared or written, and a hash only when these have one.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The struct that `every`, and those of the other texts that the elements of
the type `t` allow, declare: `copied`, `equal` and `written`. The names in the
texts stand for the types that `σ` gives. -/
def sequenceDecl (prog : Program) (t : Ty) (σ : List (Name × Ty)) (every copied equal written : String) :
    Option StructDecl := do
  let read := fromSource (("K", t) :: σ) []
  let copies := copyingOf prog t != .none
  let compares := t != .noneType && equatable prog t
  let writes := printable prog t
  let sd ← joined ((read every).toList ++ (if copies then (read copied).toList else []) ++
    (if compares then (read equal).toList else []) ++ (if writes then (read written).toList else []))
  pure { sd with
    methods := sd.methods.map FunDecl.inLists
    copying := if copies then .explicit else .none
    conformances := ["Movable", "Deinitable", "Sized", "Boolable", "Defaultable"] ++
      (if compares then ["Equatable"] else []) ++ (if writes then ["Writable"] else []) ++
      if hashable prog t then ["Hashable"] else [] }

/-- The struct of the deques of elements of the type `t`, named `s`. -/
def dequeDecl (prog : Program) (s : Name) (t : Ty) : Option StructDecl :=
  sequenceDecl prog t [("Ring", .struct s)] dequeSource copiedDequeSource equalDequeSource writtenDequeSource

/-- The struct of the linked lists of elements of the type `t`, named `s`. -/
def linkedListDecl (prog : Program) (s : Name) (t : Ty) : Option StructDecl :=
  sequenceDecl prog t [("Links", .struct s), ("Maybe", .struct (optionalName (Print.tyText t)))]
    linkedListSource copiedLinkedListSource equalLinkedListSource writtenLinkedListSource

/-- The struct of the heaps of elements of the type `t`, named `s`. -/
def heapDecl (s : Name) (t : Ty) : Option StructDecl := do
  let sd ← fromSource [("K", t), ("Heap", .struct s)] [] heapSource
  pure { sd with
    methods := sd.methods.map FunDecl.inLists
    copying := .explicit
    conformances := ["Movable", "Deinitable", "Sized", "Defaultable"] }

/-- The struct of the sets of numbers below `n`, named `s`. -/
def bitSetDecl (s : Name) (n : Nat) : Option StructDecl := do
  let n := if n ≥ negativeLength then 0 else n
  let lanes : VectorTy := ⟨.bool, n⟩
  let read := fromSource [("Bits", .struct s), ("Lanes", lanes.ty)] [("N", toString n)]
  let sd ← joined ((read bitSetSource).toList ++
    if n > 1 && n < unknownLength && lanes.wellFormed then (read lanesBitSetSource).toList else [])
  pure { sd with
    copying := .explicit
    conformances := ["Movable", "Deinitable", "Sized", "Boolable", "Defaultable", "Writable"] }

end MojoGrimoire.Parse
