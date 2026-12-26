import MojoGrimoire.Check.Generics
import MojoGrimoire.Parse.TupleTypes

/-!
What the methods of a dictionary, a set and an optional value need of the types of their entries
(#1332, #2051, #2056), beyond what the types `Dict[K, V]` and `Set[T]` ask of them.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The callee of a call of the method `m` of a dictionary, a set or an optional value of the type
`t` that may destroy a key or a value, when one of these cannot be destroyed: it has a `where`
that does not hold, or, for a type parameter, is not known to (#2051). -/
def unmetEntryMethod? (prog : Program) (t : Ty) (m : Name) : Option Name := do
  let .struct s := t | none
  let destroys ← [("Dict", destroyingDictMethods), ("Set", ["add", "clear"]), ("Optional", ["or_else"])].lookup (← genericOf? s)
  guard (destroys.contains m)
  let u ← (← appliedArguments prog s).find? (lacksBound prog · "Deinitable")
  pure (unmetCallee (isArchetype prog (typeName u)) m)

end MojoGrimoire.Parse
