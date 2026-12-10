import MojoGrimoire.Core.Program

/-!
The names of the standard library's prelude that an assignment without
`var` may not take as its target, as the pinned compiler reports it (#411),
and the traits of the prelude that a struct may declare (#435). The lookup
that uses the first is the environment's (`MojoGrimoire.Check.Env`); the
check of a struct's conformances uses the second
(`MojoGrimoire.Check.checkConformances`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The names of the standard library's prelude that an assignment without
`var` may not take as its target, as the pinned compiler says,
"expression must be mutable in assignment" (#411): the names the model
knows, the functions `len`, `print` and `range`, the types `Int`, `Bool`,
`None`, `NoneType` and `Array`, and the traits that a struct may declare;
the functions `abs` and `min`, which #243 brings in, `max` and `pow`;
`StringLiteral` and `Writable`; and the types, traits and functions probed
for #436. A name of no declaration is the compiler's "implicit declaration",
which has no class. -/
def preludeNames : List Name :=
  ["len", "print", "range", "abs", "min", "max", "pow", "Int", "Bool", "None", "NoneType",
   "Array", "Copyable", "Movable", "ImplicitlyCopyable", "TrivialRegisterPassable",
   "StringLiteral", "Writable", "Dict", "Optional", "Float64", "UInt", "Tuple", "Span",
   "Error", "Some", "Equatable", "Hashable", "ord", "chr", "hash", "swap", "repr",
   "reversed", "enumerate", "zip", "input"]

/-- The traits of the standard library's prelude that a struct may declare
(#435): every trait that the pinned compiler's prelude imports. Each was
probed as the only conformance of a struct with one `Int` field: the
compiler accepts it, or rejects it only for a requirement the struct does
not implement, which the model does not check (#857). A conformance of
none of these names is the compiler's "use of unknown declaration",
`unknownVariable`. -/
def preludeTraits : List Name :=
  ["Absable", "AnyType", "Boolable", "Comparable", "Copyable", "Defaultable", "Deinitable",
   "EnumLike", "Equatable", "Floatable", "FloatableRaising", "Hashable", "Identifiable",
   "ImplicitlyCopyable", "Indexer", "Intable", "IntableRaising", "Iterable", "IterableOwned",
   "Iterator", "KeyElement", "Movable", "RegisterPassable", "ReversibleRange", "Roundable",
   "Sized", "SizedRaising", "TrivialRegisterPassable", "Writable", "Writer"]

end MojoGrimoire.Check
