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
`Defaultable`, `Deinitable`, `Equatable`, `Floatable`,
`FloatableRaising`, `Hashable`, `Identifiable`, `ImplicitlyCopyable`,
`Indexer`, `Intable`, `IntableRaising`, `Iterable`, `IterableOwned`,
`Iterator`, `KeyElement`, `Movable`, `RegisterPassable`,
`ReversibleRange`, `Roundable`, `Sized`, `SizedRaising`,
`TrivialRegisterPassable`, `Writable` and `Writer`: the names of the
prelude that Mojo accepts as a trait, in the constraint `T: NAME & AnyType`
of a parameter. Each is a name of the prelude, which an assignment may not
change. They are also the traits a struct may declare, and the traits a type
place may name (`MojoGrimoire.Check.nameKind`); a conformance of a name
of nothing is Mojo's "use of unknown declaration", `unknownVariable`
(`MojoGrimoire.Check.checkConformances`).
:::

:::readable MojoGrimoire.Check.preludeNonTraits
*Definition: names in scope that are not traits.* Besides its traits, every
program has in scope the types, aliases, functions and values of the
standard library's prelude, such as `Int8`, `SIMD`, `String`, `None`,
`deinit`, `len`, `sort` and `open`, the package `std`, and the names that
Mojo itself defines, `__mlir_attr`, `__mlir_deferred_attr`,
`__mlir_deferred_type`, `__mlir_op`, `__mlir_type` and
`__is_run_in_comptime_interpreter`. These 139 names are listed here.
An assignment without `var` to any of them, or an augmented one, is
"expression must be mutable". For example, `deinit = 1` needs a mutable
binding named `deinit` in scope. An assignment to the prelude type
`List` is outside the subset.
:::

:::readable MojoGrimoire.Check.preludeTypes MojoGrimoire.Check.preludeGenerics MojoGrimoire.Check.preludeValues MojoGrimoire.Check.preludeFunctions MojoGrimoire.Check.preludeOverloaded MojoGrimoire.Check.preludeDynamic
*Definition: the kinds of the prelude's names.* Each name of the prelude
that is not a trait is one of these: a type a value may have, such as
`Int8`, `Float64` or `StopIteration`; a generic type whose parameters a
type place must bind, such as `SIMD`, `Optional` or `Span`, which is
"not concrete" alone; a compile-time value that is no function, the
origins, `SomeTypeList` and `std`; a function declared once, such as
`print`, `abs` or `swap`; an overloaded function, such as `len`, `min` or
`range`; or a value known only when the program runs,
`__is_run_in_comptime_interpreter`. Each was probed as a variable's type
and as the element type of a list, which give the error of its kind
(`MojoGrimoire.Check.nameError`). The five `__mlir_` names are Mojo's own
and have no kind here.
:::

:::readable MojoGrimoire.Check.preludeNames
*Definition: names of the prelude.* An assignment without `var` whose
target is a name of the prelude, with no variable in scope of that name,
assigns the library's declaration, which may not change: Mojo reports
"expression must be mutable". The names are those that are not traits,
`preludeNonTraits`, and the traits, `preludeTraits`, so that `Int8 = 1`,
`sort += 1` and `Sized = 1` may not change their declaration. A struct or a
function of the program of that name hides it, and an assignment to that
declaration is `immutablePlace` as well. A name of no declaration, such as
`Set` or `sum`, is Mojo's "implicit declaration", which has no class.
:::

:::readable MojoGrimoire.Check.unsubscriptablePreludeNames
*Definition: values of the prelude with no subscript.* `None`,
`__is_run_in_comptime_interpreter`, a `Bool`, the origins
`ImmStaticOrigin`, `ImmUnsafeAnyOrigin`, `ImmUntrackedOrigin`,
`ImmutAnyOrigin`, `MutAnyOrigin`, `MutUnsafeAnyOrigin` and
`MutUntrackedOrigin`, and the package `std` are values whose type has
neither `__getitem__` nor `__setitem__`. An assignment to a subscript of
one, such as `None[0] = 1`, is `notAList`, before the subscript's indices
and the value.
:::

:::readable MojoGrimoire.Check.valueFirstPreludeNames
*Definition: names of the prelude whose value comes first.* `None` and
`__is_run_in_comptime_interpreter` are the names of the prelude whose
assignment reports a name of its value that names nothing in scope before
it reports that the name may not change: `None = zz` is `unknownVariable`,
where `len = zz` is `immutablePlace`. An augmented assignment,
`None += zz`, reports the name first.
:::

:::readable MojoGrimoire.Check.rangeParams
*Definition: the parameters of `range`.* The standard library's `range`
called with $`n` arguments takes that many numbers of the type of the
range's elements, read: `end`; `start`
and `end`; or `start`, `end` and `step`. With no argument it has one, and
with more than three it has three, so that a wrong number of arguments is
rejected against them.
:::

```pins
MojoGrimoire.Check.preludeTraits 8328280624661020367

MojoGrimoire.Check.preludeNames 15789160787038729116

MojoGrimoire.Check.preludeNonTraits 662927319026913186

MojoGrimoire.Check.unsubscriptablePreludeNames 14244868146337956634

MojoGrimoire.Check.valueFirstPreludeNames 8240892704630861092

MojoGrimoire.Check.preludeTypes 5085162377294345410

MojoGrimoire.Check.preludeGenerics 8655498686939736190

MojoGrimoire.Check.preludeValues 12646010381109410564

MojoGrimoire.Check.preludeFunctions 10368463530357598349

MojoGrimoire.Check.preludeOverloaded 11641034388329349266

MojoGrimoire.Check.preludeDynamic 16537114536942710878

MojoGrimoire.Check.rangeParams 12928518972267560427
```
