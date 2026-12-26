import MojoGrimoire.Core.StaticTuple

/-!
How many arguments in brackets the generic types of the library take (#1770,
#2060, #2061).

`Dict[K, V]` and `Set[T]` have a last parameter that a program may leave out:
what hashes the keys. A type and a number are no such value, so
`Dict[Int, Int, Int]` is an argument that does not fit, and not one too many.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a parameter in brackets of a type of the library takes. -/
inductive TypeSlot where
  | type
  | number
  | hasher
  | builder
  deriving DecidableEq

/-- The parameters in brackets of the generic type `g` of the library, in order,
where the model reads each number of arguments. -/
def typeSlots? : Name → Option (List TypeSlot)
  | "Dict" | "DictEntry" => some [.type, .type, .builder]
  | "Set" | "Counter" => some [.type, .builder]
  | "DefaultHashBuilder" => some [.hasher]
  | "Deque" | "LinkedList" | "BinaryHeap" => some [.type]
  | "StaticTuple" => some [.type, .number]
  | "BitSet" | "IndexList" => some [.number]
  | _ => none

/-- How many of the parameters `slots` a type that is written must give. -/
def neededSlots (slots : List TypeSlot) : Nat := (slots.filter (· != .builder)).length

/-- Whether the `n` arguments in brackets of the generic type `g` leave out one that
it needs. A value of such a type has no initializer. -/
def lacksArguments (g : Name) (n : Nat) : Bool :=
  (typeSlots? g).any fun slots => n < neededSlots slots

end MojoGrimoire.Check
