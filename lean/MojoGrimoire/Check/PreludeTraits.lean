import MojoGrimoire.Core.TypeValue
import MojoGrimoire.Check.Errors

/-!
The traits of the prelude: those that each inherits, and those that the types of
the prelude conform to (#1333).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The traits of the prelude that its trait `k` inherits, those that they
inherit among them. `KeyElement` is another name for the three together. -/
def preludeParents : Name → List Name
  | "Comparable" => ["Equatable"]
  | "KeyElement" => ["Equatable", "Hashable", "Movable"]
  | "Copyable" | "RegisterPassable" => ["Movable"]
  | "ImplicitlyCopyable" => ["Copyable", "Movable"]
  | "Iterator" => ["Deinitable", "Movable"]
  | "TrivialRegisterPassable" => ["Copyable", "Deinitable", "ImplicitlyCopyable", "Movable", "RegisterPassable"]
  | _ => []

/-- The traits of `std.math` that its functions ask for (#2047). -/
def mathTraitNames : List Name :=
  ["Ceilable", "Floorable", "Truncable", "CeilDivable", "DivModable"]

/-- The traits of the prelude that `Int` and the other number types conform to. -/
def intTraits : List Name :=
  ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Writable", "Stringable",
   "Representable", "Equatable", "Comparable", "Hashable", "Boolable", "Intable", "Indexer",
   "Absable", "Defaultable", "KeyElement", "RegisterPassable", "TrivialRegisterPassable", "Sized",
   "Roundable"] ++ mathTraitNames

/-- The traits of the prelude that `Bool` conforms to. -/
def boolTraits : List Name :=
  ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Writable", "Stringable",
   "Representable", "Equatable", "Comparable", "Hashable", "Boolable", "Intable", "Floatable",
   "Defaultable", "KeyElement", "RegisterPassable", "TrivialRegisterPassable"]

/-- The traits of the prelude that `String` conforms to. -/
def stringTraits : List Name :=
  ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Writable", "Stringable",
   "Representable", "Equatable", "Comparable", "Hashable", "Boolable", "Defaultable",
   "KeyElement", "IntableRaising", "FloatableRaising", "Writer", "PathLike", Name.ofLibrary "PathLike"]

/-- The traits of the prelude that `Error` conforms to. -/
def errorTraits : List Name :=
  ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Writable"]

/-- The traits of the prelude that `StaticString`, the type of a text of the
compiler, conforms to. -/
def staticStringTraits : List Name :=
  ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Writable", "Equatable", "Hashable",
   "Boolable", "Defaultable", "KeyElement", "RegisterPassable", "TrivialRegisterPassable", "PathLike", Name.ofLibrary "PathLike"]

/-- The traits of `Never`: those that a type has whose values need nothing. -/
def neverTraits : List Name :=
  ["AnyType", "Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "RegisterPassable", "TrivialRegisterPassable"]

/-- The error of a value of the type `t` that a variable or a part of a value would keep, when it is the name of
a generic type or of a function that lacks its parameters in brackets (`openTypeValue?`, `openFunction?`). -/
def openNameError? (t : Ty) : Option CheckError :=
  match openFunction? t with
  | some f => some (.arityMismatch f 1 0)
  | none => (openTypeValue? t).map .typeAsValue

/-- The error of the type `t` where one with the trait `k` is asked for. The name
of a generic type alone gives a parameter no type at all (`typeAsValue`), and that of a function
one that has no traits. -/
def lackedTrait (k : Name) (t : Ty) : CheckError :=
  match (openTypeValue? t).filter fun _ => (openFunction? t).isNone with
  | some x => .typeAsValue x
  | none => .typeMismatch (.struct k) t

/-- Whether an argument of the type `t` lacks the trait `k` although the type in
brackets has it: the value `None` is neither `Writable` nor `Defaultable`, and
`NoneType` is both. -/
def valueLacks (t : Ty) (k : Name) : Bool := t == .noneType && ["Writable", "Defaultable"].contains k

end MojoGrimoire.Check
