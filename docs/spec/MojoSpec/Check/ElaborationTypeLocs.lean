import VersoManual
import MojoGrimoire.Check.ElaborationTypeLocs
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Located operands in states of the same shape" =>

:::moduleDocs (fingerprint := "10833850172901742577")
:::

:::readable MojoGrimoire.Check.TypeCleanup.Agrees MojoGrimoire.Check.TypeCleanup.Agrees.ret MojoGrimoire.Check.TypeCleanup.Agrees.bind (fingerprint := "13630290736029108597")
An action agrees in two states when it succeeds in both, leaves each unchanged, and gives the same value in both. A value given at once agrees, and so does a sequence of actions that each agree.
:::

:::readable MojoGrimoire.Check.TypeCleanup.Aligned.find_key MojoGrimoire.Check.TypeCleanup.Same.found MojoGrimoire.Check.TypeCleanup.Same.any MojoGrimoire.Check.TypeCleanup.key_access (fingerprint := "1329443925177427676")
In two lists of bindings with the same names, declared types and access modes, position by position, the innermost binding of a name has the same name, type and mode in both. So in two states of the same shape, anything found from that binding's name, type and mode is the same, such as whether it may be changed through.
:::

:::readable MojoGrimoire.Check.TypeCleanup.placeMutable_agrees MojoGrimoire.Check.TypeCleanup.passedMutable_agrees MojoGrimoire.Check.TypeCleanup.findVar_some MojoGrimoire.Check.TypeCleanup.hidden_agrees (fingerprint := "17846973872456822019")
Whether a place may be changed through, and whether it passes on a mutable reference, agree in two states of the same shape. A variable that hides a name is found in one exactly when it is found in the other, so a choice made on it agrees when each branch does.
:::

:::readable MojoGrimoire.Check.TypeCleanup.probe_agrees (fingerprint := "8634273751091784741")
Typing a place, and making anything of its type or nothing when it has none, agrees in two states of the same shape: a place has a type in one exactly when it has the same type in the other.
:::

:::readable MojoGrimoire.Check.TypeCleanup.lateCall_agrees MojoGrimoire.Check.TypeCleanup.lateArgs_agrees (fingerprint := "9252163557958904998")
Whether an operand is a subscript read late, or a call that returns a reference with one among its origin arguments at any depth, agrees in two states of the same shape.
:::

:::readable MojoGrimoire.Check.TypeCleanup.resolve_same MojoGrimoire.Check.TypeCleanup.resolved_agrees (fingerprint := "17422107135559680419")
The places that a reference may point into are the same in two states of the same shape, and so are the places of a place together with whether it passes on a mutable reference.
:::

:::readable MojoGrimoire.Check.TypeCleanup.locOfAs_agrees MojoGrimoire.Check.TypeCleanup.originsOf_agrees MojoGrimoire.Check.TypeCleanup.locOf_agrees MojoGrimoire.Check.TypeCleanup.locsOf_agrees (fingerprint := "7084936705051208243")
The origins of any operand, and whether it may be changed through, agree in two states of the same shape, with releases around it or not, whatever the treatment of temporary origin arguments. So do the locations that any operand reports.
:::
