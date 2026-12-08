import MojoGrimoire.Core.Program

/-!
The names of the standard library's prelude, which the checker knows while
it resolves names: those that an assignment may not take as its target
(#411), and the builtin declarations that resolution treats specially. The
lookups that use them are the environment's (`MojoGrimoire.Check.Env`).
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
/-- The prelude names that the compiler treats as builtin declarations while
resolving signatures. This is intentionally separate from `preludeNames`,
which also includes declarations whose assignment is immutable. -/
def resolutionPreludeNames : List Name :=
  ["len", "print", "range", "abs", "min", "max", "pow", "Int", "Bool", "None", "NoneType",
   "Array", "Copyable", "Movable", "ImplicitlyCopyable", "TrivialRegisterPassable",
   "StringLiteral", "Writable"]


end MojoGrimoire.Check
