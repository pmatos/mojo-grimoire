import VersoManual
import MojoGrimoire.Check.ElaborationDropBelow
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The second-pass induction" =>

:::moduleDocs
:::

The checks of an expression, a place, its indices, a call's arguments and a literal's elements call each other on smaller values, or on the same value at a lower level, and the measure of a call is five times the size of its value plus the level of its check. The induction over the second pass holds below a measure when each of these checks, at a wrapping of a value whose measure is below it, tracks its check of the value from every start that can destroy what the wrapping releases: it follows it, and fails where it fails. A check that gives the places an argument is read from gives them up to the releases in their indices, with the same marks.

:::readable MojoGrimoire.Check.TypeCleanup.located MojoGrimoire.Check.TypeCleanup.Located
*Definition: places up to releases.* The places an argument is read from, with the mark after it, are related to others when they are equal once every place is erased, with the same marks.
:::

:::readable MojoGrimoire.Check.TypeCleanup.DropBelow
*Definition: the induction below a measure.* The induction holds below a measure when every check of the expression, of the type of an argument, of the arguments' own types, of the elements of a literal, of a literal passed to `len` and its first element, of the arguments of a list built from them, of a place's indices together and one by one, of the origin of a transferred place, of the type of a place, and of the arguments of a call together and one by one, tracks its source check at every wrapping of a value whose measure is below it, from every start that can destroy the places the wrapping releases. The check of one index assumes that a second wrapper around it is only there for hidden cells made inside it.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_lookup MojoGrimoire.Check.TypeCleanup.tracks_lookup
Looking up a name gives bindings with the same name, declared type and access mode in two states of the same shape, and fails in both or in neither.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_operandPlace MojoGrimoire.Check.TypeCleanup.tracks_operandPlace MojoGrimoire.Check.TypeCleanup.tracks_rejectMissingGetter
The type of a place as an operand, found without reading it, is the same at a place and at a wrapping of it in two states of the same shape, a missing type included, and so is the check that rejects the read of a subscript of a struct with a setter and no getter.
:::

:::readable MojoGrimoire.Check.TypeCleanup.typePlace_step
Typing a wrapping of a place tracks typing the place when the induction holds below the measure of the typing.
:::

```pins
MojoGrimoire.Check.TypeCleanup.located 4042693815864432439

MojoGrimoire.Check.TypeCleanup.Located 17351297010389217009

MojoGrimoire.Check.TypeCleanup.DropBelow 10129080817981876673

MojoGrimoire.Check.TypeCleanup.follows_lookup 14313327396500452428

MojoGrimoire.Check.TypeCleanup.tracks_lookup 14310907706617921715

MojoGrimoire.Check.TypeCleanup.follows_operandPlace 2873556265842417066

MojoGrimoire.Check.TypeCleanup.tracks_operandPlace 8199809345637420617

MojoGrimoire.Check.TypeCleanup.tracks_rejectMissingGetter 2125044687293296267

MojoGrimoire.Check.TypeCleanup.typePlace_step 14251050013253342967
```
