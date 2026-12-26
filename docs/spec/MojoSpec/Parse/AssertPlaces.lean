import VersoManual
import MojoGrimoire.Parse.AssertPlaces
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The places of asserts" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.placeAsserts MojoGrimoire.Parse.placedAsserts MojoGrimoire.Parse.assertNames MojoGrimoire.Parse.givesPlaces
*Rule: the place of an assert.* The error of an assert of `std.testing` that does not
hold, or of a `with assert_raises():` whose block raises nothing, has the place of the
call: its line and the column of the `(` before its arguments, both from 1. In
`assert_true (x)` that is the column after the blank, and a call over several lines has
the place of its first one. An assert in a function has its own place there, wherever the
function is called from. The function is named by its import, or as a member of the
module, `testing.assert_true(x)`.

A call that gives a place itself, with `location=`, has that one instead (`TyEnv.assertedCall`).
:::

:::readable MojoGrimoire.Parse.openingPlaces MojoGrimoire.Parse.closingAt
*Definition: finding the brackets.* A `(` inside a text or a comment is none of the
program. Where the brackets of a line cannot be matched with those of the text, as beside
a t-string with a call in it, the place of an assert is not known, and its error has a `?`
instead.
:::

```pins
MojoGrimoire.Parse.placeAsserts 10123674088677246299

MojoGrimoire.Parse.givesPlaces 14564843315151719785

MojoGrimoire.Parse.placedAsserts 12709874124420974678

MojoGrimoire.Parse.assertNames 5958982240337094761

MojoGrimoire.Parse.openingPlaces 8119684660105568585

MojoGrimoire.Parse.closingAt 1947864450298556540
```
