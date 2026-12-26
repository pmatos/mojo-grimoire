import VersoManual
import MojoGrimoire.Check.PreludeTraits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.PreludeTraits` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Traits of the prelude: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.preludeParents
*Definition: what the traits of the prelude inherit.* `Comparable` inherits
`Equatable`, `Copyable` and `RegisterPassable` inherit `Movable`, and
`ImplicitlyCopyable` inherits `Copyable`. An `Iterator` is also `Movable` and
`Deinitable`. `TrivialRegisterPassable` inherits `ImplicitlyCopyable`,
`RegisterPassable` and `Deinitable`. `KeyElement` is another name for
`Equatable & Hashable & Movable`.
:::

:::readable MojoGrimoire.Check.mathTraitNames MojoGrimoire.Check.intTraits MojoGrimoire.Check.boolTraits MojoGrimoire.Check.stringTraits MojoGrimoire.Check.errorTraits MojoGrimoire.Check.staticStringTraits MojoGrimoire.Check.neverTraits
*Rule: the traits of the prelude's types.* All of these types can be copied
implicitly, moved, destroyed and written. All but `Error` are also `Equatable`,
`Hashable`, `Boolable` and `Defaultable`, and so `KeyElement`. Numbers, `Bool` and
`String` are `Comparable`. A number is also `Intable`, an `Indexer`, `Absable`,
`Roundable`, `Ceilable`, `Floorable`, `Truncable`, `CeilDivable`, `DivModable` and `Sized`,
with the length 1, and a `Bool` is `Intable` and
`Floatable`. A `String` is not `Sized`. `String`, `StaticString` and the views of a text are
`PathLike`, a trait of `std.os`. A `String` is `IntableRaising` and
`FloatableRaising`, since a conversion of a text to a number may raise. Numbers,
`Bool` and `StaticString` are `TrivialRegisterPassable`. `Never`, which has no values,
has only the traits that say how a value is copied, moved, passed and destroyed.
:::

:::readable MojoGrimoire.Check.openNameError?
*Rule: names that nothing keeps.* A variable, a tuple, a list or a text `t"{…}"` that would take the name of
a generic type alone is `typeAsValue`, and for a function without its parameters `arityMismatch`.
:::

:::readable MojoGrimoire.Check.lackedTrait
*Rule: a type without the trait asked for.* It is `typeMismatch` of the trait and the type. The name
of a generic type alone, `List`, gives a parameter no type at all, `typeAsValue`. That of a function without its parameters has a type, but
one with no traits.
:::

:::readable MojoGrimoire.Check.valueLacks
*Rule: `None` as an argument.* The value `None` gives a type parameter a type that is neither
`Writable` nor `Defaultable`, though `NoneType` in brackets is both.
:::

```pins
MojoGrimoire.Check.valueLacks 8946709772196966343

MojoGrimoire.Check.preludeParents 9842795713309622639

MojoGrimoire.Check.intTraits 5235157619583718673

MojoGrimoire.Check.boolTraits 5628433282628884940

MojoGrimoire.Check.stringTraits 10006091665278737585

MojoGrimoire.Check.errorTraits 18312651608359429847

MojoGrimoire.Check.staticStringTraits 16949199107134551892

MojoGrimoire.Check.neverTraits 4571406003567661497

MojoGrimoire.Check.mathTraitNames 1523033894448283516

MojoGrimoire.Check.lackedTrait 11633776908753499688

MojoGrimoire.Check.openNameError? 12379418482646433860
```
