import VersoManual
import MojoGrimoire.Check.ElaborationDropIndexFit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The `Int` fit of an assigned index" =>

:::moduleDocs
:::

The `Int` fit of a place read as an assigned index. A place read destroys
nothing before its subscript; requiring the copy of a type that copies
implicitly checks nothing, and an `Int` fit of any other type fails; the fit
succeeds after that copy exactly when it succeeds without it.

:::readable MojoGrimoire.Check.TypeCleanup.prePlain_place
A place read destroys nothing before its subscript, so an index wrapper may precede it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.requireImplicitCopy_implicit MojoGrimoire.Check.TypeCleanup.expectArg_ne MojoGrimoire.Check.TypeCleanup.fitsFail
*Lemma: the `Int` fit.* Requiring the copy of a type that copies implicitly checks nothing; an `Int` fit of another type fails, with or without that requirement.
:::

:::readable MojoGrimoire.Check.TypeCleanup.sameSuccess_fail MojoGrimoire.Check.TypeCleanup.sameSuccess_copyFit_ne MojoGrimoire.Check.TypeCleanup.sameSuccess_copyFit
*Lemma: the `Int` fit and the copy before it.* An `Int` fit succeeds after an implicit copy exactly when it succeeds without one, and fails the same way otherwise.
:::

:::readable MojoGrimoire.Check.TypeCleanup.bind_unit_pure
A unit-valued check followed by `pure ()` is that check.
:::

```pins
MojoGrimoire.Check.TypeCleanup.prePlain_place 12220667413569956088

MojoGrimoire.Check.TypeCleanup.requireImplicitCopy_implicit 11342124120028876859

MojoGrimoire.Check.TypeCleanup.expectArg_ne 16687105837007860124

MojoGrimoire.Check.TypeCleanup.fitsFail 597726240084510194

MojoGrimoire.Check.TypeCleanup.sameSuccess_fail 8394226396885213351

MojoGrimoire.Check.TypeCleanup.sameSuccess_copyFit_ne 2171045539861356406

MojoGrimoire.Check.TypeCleanup.sameSuccess_copyFit 9882868021641469896

MojoGrimoire.Check.TypeCleanup.bind_unit_pure 14643307561978052875
```
