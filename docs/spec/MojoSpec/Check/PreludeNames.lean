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

:::readable MojoGrimoire.Check.preludeTraits
*Definition: traits of the prelude.* The traits of the standard library's
prelude are `Absable`, `AnyType`, `Boolable`, `Comparable`, `Copyable`,
`Defaultable`, `Deinitable`, `EnumLike`, `Equatable`, `Floatable`,
`FloatableRaising`, `Hashable`, `Identifiable`, `ImplicitlyCopyable`,
`Indexer`, `Intable`, `IntableRaising`, `Iterable`, `IterableOwned`,
`Iterator`, `KeyElement`, `Movable`, `RegisterPassable`,
`ReversibleRange`, `Roundable`, `Sized`, `SizedRaising`,
`TrivialRegisterPassable`, `Writable` and `Writer`: the names of the
prelude that Mojo accepts as a trait, in the constraint `T: NAME & AnyType`
of a parameter. Each is a name of the prelude, which an assignment may not
change. They are also the traits a struct may declare: a conformance of
none of them is Mojo's "use of unknown declaration", `unknownVariable`
(`MojoGrimoire.Check.checkConformances`).
:::

:::readable MojoGrimoire.Check.preludeNames
*Definition: names of the prelude.* An assignment without `var` whose
target is a name of the standard library's prelude, with no variable in
scope of that name, assigns the library's declaration, which may not
change: Mojo reports "expression must be mutable". The names are those the
model knows, the functions `len`, `print` and `range` and the types `Int`,
`Bool`, `None`, `NoneType` and `Array`; the functions `abs`, `min`, `max`
and `pow`; `StringLiteral`; the types and functions `Dict`, `Optional`,
`Float64`, `UInt`, `Tuple`, `Span`, `Error`, `Some`, `ord`, `chr`, `hash`,
`swap`, `repr`, `reversed`, `enumerate`, `zip` and `input`; and every trait
of the prelude, `preludeTraits`, so that `Sized = 1` and `Writer += 1` may
not change their trait either. The names `Set`, `Stringable`, `isinstance`
and `sum` are not prelude declarations, so their assignments keep
`unknownVariable`, as does `String`, which is outside the subset. A struct
or a function of the program of that name hides it, and an assignment to
that declaration is `immutablePlace` as well. `List` reads as a type, so
`List = e` is outside the subset.
A name of no declaration is Mojo's "implicit declaration", which has no
class.
:::

```pins
MojoGrimoire.Check.preludeTraits 2216918239336658858

MojoGrimoire.Check.preludeNames 9189027759843640205
```
