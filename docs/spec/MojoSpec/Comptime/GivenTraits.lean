import VersoManual
import MojoGrimoire.Comptime.GivenTraits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Traits from an extension" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.State.libraryTarget?
*Convention.* An extension of a type of the library counts for each type that is made from it by a choice of its
parameters, such as `ComplexSIMD[DType.float64, 1]` for `ComplexSIMD`.
:::

:::readable MojoGrimoire.Comptime.State.extendedName? MojoGrimoire.Comptime.State.gives MojoGrimoire.Comptime.State.meetsHere
*Rule: where a struct has a trait from an extension.* `__extension P(T):` makes `P` conform to `T` in the
bodies that see the extension, once its head has been checked. There a bound `A: T` accepts `P`. The struct
itself does not conform, so a type that holds it does not see the trait either. In the body of a generic
function that is given `P`, the trait holds.
:::

:::readable MojoGrimoire.Comptime.State.conformsIn MojoGrimoire.Comptime.witnessCall
*Rule: `conforms_to`.* `conforms_to(P, T)` is false where the program writes the type `P` itself, even when
an extension gives `T`. For a type parameter `A` that stands for `P`, `conforms_to(A, T)` is true.
:::

:::readable MojoGrimoire.Comptime.noteTurn MojoGrimoire.Comptime.noteNamed MojoGrimoire.Comptime.noteLookup MojoGrimoire.Comptime.headErrors MojoGrimoire.Comptime.madeFrom MojoGrimoire.Comptime.headsAbove MojoGrimoire.Comptime.bodyTurn
*Rule: when the head of an extension is checked.* The heads of the main file are checked at the place of its
first extension. The heads of the extensions of one struct that a body sees are checked earlier when that body
looks up a member of the struct. A struct of the main file whose initializer or copy is made by the
language looks up the types of its fields at its own place. What the types of its fields and the signatures of its
initializers look up counts there too, and what its methods look up counts after all functions. The heads of other files come after the main file. What is wrong in a
head is reported at that time. So a function above every extension that passes a `P` for `A: T` without
having used a member of `P` is an error.
:::

:::readable MojoGrimoire.Comptime.checkedOrder MojoGrimoire.Comptime.textOrder
*Rule: the order of the bodies.* In the main file the bodies of functions come first, in the order of the text,
then the members of structs and extensions, and then the other files.
:::

:::readable MojoGrimoire.Comptime.besideCondition
*Rule: the condition of the struct.* The `where` of a struct is not known in its extensions.
:::

```pins

MojoGrimoire.Comptime.State.libraryTarget? 17549521071430172068

MojoGrimoire.Comptime.State.extendedName? 15032943109768653811

MojoGrimoire.Comptime.State.gives 6672696673053329300

MojoGrimoire.Comptime.State.meetsHere 5111833759748339307

MojoGrimoire.Comptime.State.conformsIn 1262773884667299397

MojoGrimoire.Comptime.witnessCall 14296104827252404587

MojoGrimoire.Comptime.noteTurn 16656206800703465179

MojoGrimoire.Comptime.noteLookup 3533421303164539999

MojoGrimoire.Comptime.headErrors 5785694002934967845

MojoGrimoire.Comptime.madeFrom 11916113664235109423

MojoGrimoire.Comptime.headsAbove 13343184840895054206

MojoGrimoire.Comptime.bodyTurn 17242640434965979214

MojoGrimoire.Comptime.checkedOrder 3279282315248050162

MojoGrimoire.Comptime.textOrder 10130877382946859774

MojoGrimoire.Comptime.besideCondition 5502165169510707454

MojoGrimoire.Comptime.noteNamed 4934261859609787071

```
