import VersoManual
import MojoGrimoire.Check.ElaborationTypeLocs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Located operands in states of the same shape" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.TypeCleanup.Agrees MojoGrimoire.Check.TypeCleanup.Agrees.ret MojoGrimoire.Check.TypeCleanup.Agrees.bind
An action agrees in two states when it succeeds in both, leaves each unchanged, and gives the same value in both. A value given at once agrees, and so does a sequence of actions that each agree.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Same.access MojoGrimoire.Check.TypeCleanup.placeMutable_agrees MojoGrimoire.Check.TypeCleanup.passedMutable_agrees MojoGrimoire.Check.TypeCleanup.hidden_agrees
In two states of the same shape, the innermost binding of a name has the same access mode in both, or is missing in both. So whether a place may be changed through, and whether it passes on a mutable reference, agree in the two states. A variable that hides a name is found in one exactly when it is found in the other, so a choice made on it agrees when each branch does.
:::

:::readable MojoGrimoire.Check.TypeCleanup.probe_agrees
Typing a place, and making anything of its type or nothing when it has none, agrees in two states of the same shape: a place has a type in one exactly when it has the same type in the other.
:::

:::readable MojoGrimoire.Check.TypeCleanup.lateCall_agrees MojoGrimoire.Check.TypeCleanup.lateArgs_agrees
Whether an operand is a subscript read late, or a call that returns a reference with one among its origin arguments at any depth, agrees in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.resolve_same MojoGrimoire.Check.TypeCleanup.resolved_agrees
The places that a reference may point into are the same in two states of the same shape, and so are the places of a place together with whether it passes on a mutable reference, by any test of mutability that agrees in the two states.
:::

:::readable MojoGrimoire.Check.TypeCleanup.locOfAs_agrees MojoGrimoire.Check.TypeCleanup.originsOf_agrees MojoGrimoire.Check.TypeCleanup.locOf_agrees MojoGrimoire.Check.TypeCleanup.locsOf_agrees
The origins of any operand, and whether it may be changed through, agree in two states of the same shape, with releases around it or not, whatever the treatment of temporary origin arguments, by any test of mutability that agrees in the two states. So do the locations that any operand reports.
:::


:::readable MojoGrimoire.Check.TypeCleanup.intElem_agrees MojoGrimoire.Check.TypeCleanup.intElemBool_agrees
Deciding whether a place is the element of an `Int` gives the same answer
in two states of the same shape, and reads them only.
:::

```pins
MojoGrimoire.Check.TypeCleanup.Agrees 2564205261818135548

MojoGrimoire.Check.TypeCleanup.Agrees.ret 15401292231508845960

MojoGrimoire.Check.TypeCleanup.Agrees.bind 6582295430237572765

MojoGrimoire.Check.TypeCleanup.Same.access 9165363272858641013

MojoGrimoire.Check.TypeCleanup.placeMutable_agrees 1071810354246241850

MojoGrimoire.Check.TypeCleanup.passedMutable_agrees 11362201119432844649

MojoGrimoire.Check.TypeCleanup.hidden_agrees 5131610606988918992

MojoGrimoire.Check.TypeCleanup.probe_agrees 8634273751091784741

MojoGrimoire.Check.TypeCleanup.lateCall_agrees 16357012946887222251

MojoGrimoire.Check.TypeCleanup.lateArgs_agrees 15101192868421035530

MojoGrimoire.Check.TypeCleanup.resolve_same 9971201489587861283

MojoGrimoire.Check.TypeCleanup.resolved_agrees 3763216373249606560

MojoGrimoire.Check.TypeCleanup.locOfAs_agrees 12976461869826135084

MojoGrimoire.Check.TypeCleanup.originsOf_agrees 8522293111656141430

MojoGrimoire.Check.TypeCleanup.locOf_agrees 7467287052933540909

MojoGrimoire.Check.TypeCleanup.locsOf_agrees 7687847149881249019

MojoGrimoire.Check.TypeCleanup.intElem_agrees 11243399415502246688

MojoGrimoire.Check.TypeCleanup.intElemBool_agrees 9697248432039859732
```
