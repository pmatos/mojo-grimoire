import MojoGrimoire.Core.Library

/-!
Which orderings the operations of an `Atomic` take, and its scope (#1906).

Both are texts in the names that a program's `Atomic` gets: an operation that
names an ordering is a method of its own (`orderedForm`), and the scope stands
among the arguments of the type.
-/

namespace MojoGrimoire.Core

/-- The orderings that an operation of an `Atomic` can name, from the one that
orders nothing else to the one that all agree on, which is the default (#2069). -/
def orderings : List (Name × Int) :=
  [("relaxed", 0), ("acquire", 1), ("release", 2), ("acquire_release", 3), ("sequential", 4)]

/-- The mark of an ordering whose number the compile-time pass finds (#1906). -/
def orderingMark : Name := "$ordering"

/-- What the name of the scope of an `Atomic` starts with, among its arguments. Two values
of different scopes have different types. -/
def scopeStart : String := "scope="

/-- Whether `t` is the scope of an `Atomic`, among its arguments. -/
def isAtomicScope : Ty → Bool
  | .struct s => s.startsWith scopeStart
  | _ => false

/-- Whether the call of `f` with `args`, whose first after a receiver are the numbers of
orderings, is an operation of an `Atomic` that does not take its ordering: what only
reads has nothing to release, and what only writes nothing to acquire. -/
def refusesOrdering (f : Name) (args : List Expr) : Bool :=
  if !f.startsWith "Atomic[" then false else
  match f.splitOn ("." ++ orderedForm "") with
  | [_, m] =>
    let refused : List Int := if m.startsWith "load" || m.startsWith "$load" then [2, 3]
      else if m.startsWith "store" || m.startsWith "$store" then [1, 3] else []
    (args.take 2).any fun | .int k => refused.contains k | _ => false
  | _ => false

end MojoGrimoire.Core
