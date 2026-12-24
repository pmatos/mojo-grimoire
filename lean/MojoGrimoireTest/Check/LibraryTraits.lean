import MojoGrimoire.Check.Generics
import MojoGrimoire.Parse.Infer

/-!
Tests of the traits of the prelude that types of the language meet
(`conformsTo`, #1333): the table of `tests/sweep/library-traits/README.md` for
the types that no declaration describes, and the traits that follow from
others.
-/

namespace MojoGrimoireTest.Check.LibraryTraits

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A program with one struct, `S`, that has the conformances `cs`. -/
private def withStruct (cs : String) : Option Program :=
  (parse s!"struct S({cs}):\n    var x: Int\n\n\ndef main():\n    print(1)\n").toOption

/-- Whether `S`, with the conformances `cs`, meets the bound `k`. -/
private def meets (cs : String) (k : Name) : Option Bool :=
  (withStruct cs).map (conformsTo · (.struct "S") k)

/-- Which of the bounds `ks` the type `t` meets. -/
private def met (t : Ty) (ks : List Name) : Option (List Name) :=
  (withStruct "Movable").map fun prog => ks.filter (conformsTo prog t)

private def asked : List Name :=
  ["ImplicitlyCopyable", "Comparable", "Hashable", "Boolable", "Intable", "Sized", "Defaultable", "Roundable"]

#guard met .int asked == some asked
#guard met .bool asked == some ["ImplicitlyCopyable", "Comparable", "Hashable", "Boolable", "Intable", "Defaultable"]
#guard met .string asked == some ["ImplicitlyCopyable", "Comparable", "Hashable", "Boolable", "Defaultable"]
#guard met (.list .int) asked == some ["Hashable", "Boolable", "Sized", "Defaultable"]
#guard met (.array .int 2) asked == some ["Comparable", "Hashable", "Sized", "Defaultable"]
-- What a list or an array holds decides the rest, not what a list needs for itself.
#guard met (.list (.struct "S")) asked == some ["Boolable", "Sized", "Defaultable"]
#guard met (.array (.struct "S") 2) asked == some ["Sized"]

-- `KeyElement` is another name for its three parts, and gives no `Copyable`.
#guard meets "Equatable, Hashable, Movable" "KeyElement" == some true
#guard meets "Equatable, Movable" "KeyElement" == some false
#guard meets "KeyElement" "Hashable" == some true
#guard meets "KeyElement" "Copyable" == some false
-- A trait gives the traits it inherits.
#guard meets "Comparable" "Equatable" == some true
#guard meets "Equatable" "Comparable" == some false

end MojoGrimoireTest.Check.LibraryTraits
