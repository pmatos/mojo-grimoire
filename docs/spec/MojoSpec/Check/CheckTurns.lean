import VersoManual
import MojoGrimoire.Check.CheckTurns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "When compile-time code is checked: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.Turn MojoGrimoire.Check.Site MojoGrimoire.Check.defaultPart MojoGrimoire.Check.Checks
*Definition: the checks of compile-time code.* The check of a constant, of a
claim or of a default value is a function of its own that nothing in the text
of the program calls. A use of the constant calls it. A check that no use has
brought forward has a turn: before all else, for a name that the file declares
twice; in the first round, with its trait or a struct that has the trait, for a
name that a trait declares twice, at least once for a constant, and at its
place in the file for the rest; with the members of its struct;
after the bodies, for an unused constant of a function; or when the
struct's traits are looked at. The functions that a `lambda` in a default value makes are checked
with that value.
:::

:::readable MojoGrimoire.Check.traitsPart MojoGrimoire.Check.wherePart
*Definition: the parts with conditions.* The conditions on the traits of a struct, and the
`where` of each of its methods, are parts of the struct like its fields. Whether a type
meets such a condition is asked of the whole type, so the part needs what the struct of
that type holds.
:::

```pins
MojoGrimoire.Check.Turn 9796744951750374366

MojoGrimoire.Check.Site 6812137014686764686

MojoGrimoire.Check.defaultPart 16856918516148023016

MojoGrimoire.Check.traitsPart 10403935057673324871

MojoGrimoire.Check.wherePart 5501735093001440511

MojoGrimoire.Check.Checks 8238357275494105378
```
