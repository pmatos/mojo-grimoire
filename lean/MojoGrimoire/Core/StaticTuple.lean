import MojoGrimoire.Core.Library

/-!
The types of tuples of a fixed number of values of one type (#2060).

`StaticTuple[T, n]` holds `n` values of the type `T` as one value, like a
number: a subscript gives a copy of an element and stores one, and nothing
refers to an element. It is a struct whose hidden array holds the elements.
The number is written as a type where its name is read (`literalTy`).
`IndexList[n]` is such a type for `n` values of the type `Int`, with operators.
-/

namespace MojoGrimoire.Core

/-- Whether `s` names a type of lists of indices, `IndexList[n]`. -/
def isIndexListName (s : Name) : Bool := genericOf? s == some "IndexList"

/-- Whether `s` names a type of static tuples, or of lists of indices, which
are static tuples of `Int` with operators. -/
def isStaticTupleName (s : Name) : Bool := genericOf? s == some "StaticTuple" || isIndexListName s

/-- The number that `t` stands for, if it is one written as a type
(`literalTy`). -/
def typeNumber? : Ty → Option Nat
  | .struct s => if s.startsWith "$#" then (s.drop 2).toNat? else none
  | _ => none

/-- The name of the type of the static tuples of `n` elements, whose type is
written `t`. -/
def staticTupleName (t : String) (n : Nat) : Name := appliedName "StaticTuple" [t, toString n]

/-- The name of the type of the lists of `n` indices, which are numbers of the type
`t` where it is not `Int64`. -/
def indexListName (n : Nat) (t : Option Ty := none) : Name :=
  appliedName "IndexList" (toString n :: match t with
    | some (.num k) => [k.name]
    | _ => [])

/-- The number of the numbers in a list of the type named `s`, and their type, if it
is one of lists of indices. -/
def indexType? (s : Name) : Option (Nat × NumTy) := do
  guard (isIndexListName s)
  let args := ((s.drop "IndexList[".length).dropEnd 1).toString.splitOn ", "
  let n ← args.head?.bind (·.toNat?)
  let t ← match args.drop 1 with
    | [] => some (.int .int64)
    | t :: _ => NumTy.all.find? (·.name == t)
  pure (n, t)

/-- Whether `m` is the method of a static tuple that takes an index in
brackets: `get[1]`. -/
def isStaticMethod (m : Name) : Bool := m.startsWith "get[" && m.endsWith "]"

/-- The callee of an argument of `Index(…)` until its type is known: it is what
`Int(…)` makes of it. -/
def asIndexCall : Name := "$Index"

end MojoGrimoire.Core
