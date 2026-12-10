import MojoGrimoire.Core.Program

/-!
The names of the standard library's prelude that an assignment without
`var` may not take as its target, as the pinned compiler reports it (#411),
among them every trait of the prelude (#875). The lookup that uses them is
the environment's (`MojoGrimoire.Check.Env`); the check of a struct's
conformances uses the traits (`MojoGrimoire.Check.checkConformances`,
#435).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The traits of the standard library's prelude: every trait that the
pinned compiler's prelude imports (#875). Each name was probed as the
constraint `T: NAME & AnyType` of a function's parameter, which the
compiler accepts only for a trait in scope; no other name of the prelude
passes. An assignment without `var` to each is "expression must be
mutable in assignment", and an augmented one "expression must be mutable
for in-place operator destination". They are also the traits a struct
may declare (#435): each was probed as the only conformance of a struct
with one `Int` field, which the compiler accepts, or rejects only for a
requirement the struct does not implement, which the model does not check
(#857). A conformance of none of these names is the compiler's "use of
unknown declaration", `unknownVariable`. -/
def preludeTraits : List Name :=
  ["Absable", "AnyType", "Boolable", "Comparable", "Copyable", "Defaultable", "Deinitable",
   "EnumLike", "Equatable", "Floatable", "FloatableRaising", "Hashable", "Identifiable",
   "ImplicitlyCopyable", "Indexer", "Intable", "IntableRaising", "Iterable", "IterableOwned",
   "Iterator", "KeyElement", "Movable", "RegisterPassable", "ReversibleRange", "Roundable",
   "Sized", "SizedRaising", "TrivialRegisterPassable", "Writable", "Writer"]

/-- The names of the standard library's prelude that an assignment without
`var` may not take as its target, as the pinned compiler says,
"expression must be mutable in assignment" (#411): the names the model
knows, the functions `len`, `print` and `range`, and the types `Int`,
`Bool`, `None`, `NoneType` and `Array`; the functions `abs` and `min`,
which #243 brings in, `max` and `pow`; `StringLiteral`; the types and
functions probed for #436; and every trait of the prelude,
`preludeTraits` (#875). A name of no declaration is the compiler's
"implicit declaration", which has no class. -/
def preludeNames : List Name :=
  ["len", "print", "range", "abs", "min", "max", "pow", "Int", "Bool", "None", "NoneType",
   "Array", "StringLiteral", "Dict", "Optional", "Float64", "UInt", "Tuple", "Span",
   "Error", "Some", "ord", "chr", "hash", "swap", "repr", "reversed", "enumerate", "zip",
   "input"] ++ preludeTraits

end MojoGrimoire.Check
