import MojoGrimoire.Core.Tuple
import MojoGrimoire.Check.Generics
import MojoGrimoire.Comptime.Evaluate

/-!
The traits of the types of the library that hold values of other types.

A list, an array, a tuple or an optional value conforms to some traits always,
and to others when the types of what it holds do. So whether it conforms to a
trait is a question about those types, which one of them that is a type
parameter leaves open (`tests/sweep/conditional-conformance/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The traits that the trait `k` is another name for. -/
def namedTraits (k : Name) : List Name :=
  if k == "KeyElement" then preludeParents k else [k]

/-- The types that conform to `k` just when `t` does: `t` itself, unless it is a
type of the library that holds others. None when `t` does not conform. -/
def traitParts (k : Name) : Nat → Ty → Option (List Ty)
  | 0, t => some [t]
  | n + 1, t =>
    let held (always given : List Name) (ts : List Ty) : Option (List Ty) :=
      if k == "AnyType" || always.contains k then some []
      else if given.contains k then return (← ts.mapM (traitParts k n)).flatten
      else none
    let values := ["Copyable", "Equatable", "Writable", "Hashable"]
    match t with
    | .list u => held ["Movable", "Deinitable", "Sized", "Iterable", "IterableOwned", "Boolable", "Defaultable"] values [u]
    | .array u _ =>
      held ["Movable", "Deinitable", "Sized", "Iterable", "IterableOwned"] ("Comparable" :: "Defaultable" :: values) [u]
    | _ => match writtenTy t with
      | .fn ps r _ =>
        let us := ps.toList.map (·.2.2)
        let whole := ["Movable", "Deinitable", "ImplicitlyCopyable", "RegisterPassable"] ++ values
        match appliedGeneric? r with
        | some "Optional" => held ["Boolable", "Defaultable", "Iterable", "IterableOwned"] whole us
        | some "Tuple" => held ["Sized"] ("Comparable" :: "Defaultable" :: whole) us
        | _ => some [t]
      | _ => some [t]

end MojoGrimoire.Comptime
