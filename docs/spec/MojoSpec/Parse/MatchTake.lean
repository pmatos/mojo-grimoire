import VersoManual
import MojoGrimoire.Parse.MatchTake
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Taking a value apart" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.patternBinds MojoGrimoire.Parse.anyBinds MojoGrimoire.Parse.takesApart
*Rule: which cases take a value apart.* A subject that is a new value or `x^`
belongs to the `match`. A case takes it apart when it has no `if` clause and
each name in it is a `var`. No name may stand in an alternative, in a list, or
under a further pattern in an `Optional`, and no struct or union that is taken
apart may declare a destructor or opt out of `Deinitable`. In every other case `var a` is a copy.
:::

:::readable MojoGrimoire.Parse.patternParts MojoGrimoire.Parse.movedPart MojoGrimoire.Parse.TyEnv.mark
*Definition: moving a part out.* A part that a name stands for moves out of the
value that holds it, by the move initializer of its type.
:::

:::readable MojoGrimoire.Parse.BodyScope.takeApart MojoGrimoire.Parse.BodyScope.takeWhole MojoGrimoire.Parse.BodyScope.endFields
*Rule: what moves, and what ends.* A tuple gives away all its elements one
after the other, and so does a case of a `union` with what it holds. Then,
again from left to right, each element is taken apart further, and one that no
name needs ends. A struct gives away only the fields that a name needs, and
its other fields end first, where they are. A `var a` for the whole subject is
the subject under another name: it does not move.
:::

```pins

MojoGrimoire.Parse.patternBinds 15857551965787601091

MojoGrimoire.Parse.anyBinds 10249842660312145953

MojoGrimoire.Parse.takesApart 12769515489020336689

MojoGrimoire.Parse.patternParts 14900880311038622633

MojoGrimoire.Parse.movedPart 638011828657423914

MojoGrimoire.Parse.TyEnv.mark 12566528310802348071

MojoGrimoire.Parse.BodyScope.takeApart 125641871661918606

MojoGrimoire.Parse.BodyScope.takeWhole 3087549800674474131

MojoGrimoire.Parse.BodyScope.endFields 18037765822342848745
```
