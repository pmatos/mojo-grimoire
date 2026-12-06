import VersoManual
import MojoGrimoire.Check.ElaborationDropBelow
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The second-pass induction" =>

:::moduleDocs (fingerprint := "13902760610659649773")
:::

The checks of an expression, a place, its indices, a call's arguments and a literal's elements call each other on smaller values, or on the same value at a lower level, and the measure of a call is five times the size of its value plus the level of its check. The induction over the second pass holds below a measure when each of these checks, at a wrapping of a value whose measure is below it, follows its check of the value from every start that can destroy what the wrapping releases. A check that gives the places an argument is read from gives them up to the releases in their indices, with the same marks.

:::readable MojoGrimoire.Check.TypeCleanup.located MojoGrimoire.Check.TypeCleanup.Located (fingerprint := "1009838292588861601")
*Definition: places up to releases.* The places an argument is read from, with the mark after it, are related to others when they are equal once every place is erased, with the same marks.
:::

:::readable MojoGrimoire.Check.TypeCleanup.DropBelow (fingerprint := "12546867191233880561")
*Definition: the induction below a measure.* The induction holds below a measure when every check of the expression, of the type of an argument, of the arguments' own types, of the elements of a literal, of a literal passed to `len` and its first element, of the arguments of a list built from them, of a place's indices together and one by one, of the origin of a transferred place, of the type of a place, and of the arguments of a call together and one by one, follows its source check at every wrapping of a value whose measure is below it, from every start that can destroy the places the wrapping releases.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Follows.ite MojoGrimoire.Check.TypeCleanup.follows_lift MojoGrimoire.Check.TypeCleanup.follows_throw MojoGrimoire.Check.TypeCleanup.follows_lookup (fingerprint := "15302357160769498099")
A branch on the same condition follows when each side does, a result of the program's tables follows itself, a rejection is followed by anything, and looking up a name gives bindings with the same name, declared type and access mode in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.catch_ok MojoGrimoire.Check.TypeCleanup.Follows.typedFirst (fingerprint := "7621418121090272103")
A check that handles a failure succeeds as the check does when the check succeeds. A check whose operands are typed first on a failure succeeds only when the check does, so it follows when the check does.
:::

:::readable MojoGrimoire.Check.TypeCleanup.follows_operandPlace (fingerprint := "2873556265842417066")
The type of a place as an operand, found without reading it, is the same at a place and at a wrapping of it in two states of the same shape, a missing type included.
:::

:::readable MojoGrimoire.Check.TypeCleanup.typePlace_step (fingerprint := "15537715721849281560")
Typing a wrapping of a place follows typing the place when the induction holds below the measure of the typing.
:::
