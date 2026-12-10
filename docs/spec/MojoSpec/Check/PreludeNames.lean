import VersoManual
import MojoGrimoire.Check.PreludeNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable block of the section that renders
`MojoGrimoire.Check.PreludeNames` (ADR-2026-11-15-2030). It explains the
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Names of the prelude: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.preludeNames
*Definition: names of the prelude.* An assignment without `var` whose
target is a name of the standard library's prelude, with no variable in
scope of that name, assigns the library's declaration, which may not
change: Mojo reports "expression must be mutable". The names are those the
model knows, the functions `len`, `print` and `range`, the types `Int`,
`Bool`, `None`, `NoneType` and `Array`, and the traits `Copyable`, `Movable`,
`ImplicitlyCopyable` and `TrivialRegisterPassable`; the functions `abs`,
`min`, `max` and `pow`; `StringLiteral` and `Writable`; and the types,
traits and functions `Dict`, `Optional`, `Float64`, `UInt`, `Tuple`, `Span`,
`Error`, `Some`, `Equatable`, `Hashable`, `ord`, `chr`, `hash`, `swap`,
`repr`, `reversed`, `enumerate`, `zip` and `input`. The names `Set`,
`Stringable`, `isinstance` and `sum` are not prelude declarations, so their
assignments keep `unknownVariable`, as does `String`, which is outside the
subset. A struct or a function of the program of that name hides
it: an assignment to a function of the program is outside the subset, and one
to a struct of the program is `unknownVariable`. `List` reads as a type, so
`List = e` is too. A name of no declaration is Mojo's "implicit declaration",
which has no class.
:::

:::readable MojoGrimoire.Check.preludeTraits
*Definition: traits of the prelude.* The traits a struct may declare are
those of the standard library's prelude: `Absable`, `AnyType`, `Boolable`,
`Comparable`, `Copyable`, `Defaultable`, `Deinitable`, `EnumLike`,
`Equatable`, `Floatable`, `FloatableRaising`, `Hashable`, `Identifiable`,
`ImplicitlyCopyable`, `Indexer`, `Intable`, `IntableRaising`, `Iterable`,
`IterableOwned`, `Iterator`, `KeyElement`, `Movable`, `RegisterPassable`,
`ReversibleRange`, `Roundable`, `Sized`, `SizedRaising`,
`TrivialRegisterPassable`, `Writable` and `Writer`. A conformance of none
of them is Mojo's "use of unknown declaration", `unknownVariable`
(`MojoGrimoire.Check.checkConformances`).
:::

```pins
MojoGrimoire.Check.preludeNames 3668964981225351272

MojoGrimoire.Check.preludeTraits 2216918239336658858
```
