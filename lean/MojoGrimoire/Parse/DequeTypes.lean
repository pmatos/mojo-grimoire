import MojoGrimoire.Parse.BitSetSource
import MojoGrimoire.Parse.DequeSource
import MojoGrimoire.Parse.HeapSource
import MojoGrimoire.Parse.LinkedListSource
import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.HashTypes
import MojoGrimoire.Check.OwnedEnds

/-!
The declarations of the types of deques, linked lists, heaps and sets of small
numbers (#2061), from their texts. A deque or a linked list has the methods
that copy, compare or write its elements only when they can be copied,
compared or written, and a hash only when these have one. One whose elements cannot be
destroyed lacks the methods that may destroy one.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The methods of `Deque` that may destroy an element, those that no program calls among them. A deque
has none of them when its elements cannot be destroyed (`unmetEntryMethod?`, #2051). -/
def destroyingDequeMethods : List Name :=
  ["append", "appendleft", "extend", "extendleft", "insert", "clear", "remove", "$extended", "$holding",
    "__add__", "__iadd__", "__mul__", "__imul__"]

/-- The struct that `every`, and those of the other texts that the elements of
the type `t` allow, declare: `copied`, `equal` and `written`. The names in the
texts stand for the types that `σ` gives. It has the methods `ends` only if the elements can be destroyed. -/
def sequenceDecl (prog : Program) (t : Ty) (σ : List (Name × Ty)) (every copied equal written : String)
    (ends : List Name) : Option StructDecl := do
  let read := fromSource (("K", t) :: σ) []
  let copies := copyingOf prog t != .none
  let compares := t != .noneType && heldEquatable prog t
  let writes := heldPrintable prog t
  let sd ← joined ((read every).toList ++ (if copies then (read copied).toList else []) ++
    (if compares then (read equal).toList else []) ++ (if writes then (read written).toList else []))
  let gone := if lacksBound prog t "Deinitable" then ends else []
  pure { sd with
    methods := (sd.methods.map FunDecl.inLists).filter fun fd => !gone.contains (baseName fd.name)
    statics := sd.statics.filter fun m => !gone.contains (baseName m)
    copying := if copies then .explicit else .none
    conformances := ["Movable", heldEnd prog t, "Sized", "Boolable", "Defaultable"] ++
      (if compares then ["Equatable"] else []) ++ (if writes then ["Writable"] else []) ++
      if heldHashable prog t then ["Hashable"] else [] }

/-- The struct of the deques of elements of the type `t`, named `s`. -/
def dequeDecl (prog : Program) (s : Name) (t : Ty) : Option StructDecl :=
  sequenceDecl prog t [("Ring", .struct s)] dequeSource copiedDequeSource equalDequeSource writtenDequeSource
    destroyingDequeMethods

/-- The struct of the linked lists of elements of the type `t`, named `s`. -/
def linkedListDecl (prog : Program) (s : Name) (t : Ty) : Option StructDecl :=
  sequenceDecl prog t [("Links", .struct s), ("Maybe", .struct (optionalName (Print.tyText t)))]
    linkedListSource copiedLinkedListSource equalLinkedListSource writtenLinkedListSource ["clear"]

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
