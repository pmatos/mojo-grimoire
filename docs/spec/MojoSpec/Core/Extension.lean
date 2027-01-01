import VersoManual
import MojoGrimoire.Core.Extension
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What an extension is" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Core.extensionDecorator MojoGrimoire.Core.extendsDecorator MojoGrimoire.Core.extensionIn MojoGrimoire.Core.Program.decoratorsAt MojoGrimoire.Core.Program.extensionOf MojoGrimoire.Core.Extension MojoGrimoire.Core.Program.extensions MojoGrimoire.Core.Program.extensionsOf
*Definition: an extension.* `__extension P(T):` is a declaration of its own. It
adds methods, static methods, initializers and constants to the struct `P`,
which is declared elsewhere, and it lists traits that `P` gets by it. A struct
may have any number of extensions, before it or after it in the text, and in
other files. Each has a number here, the names of its constants, the traits that it
gives, those that it lists in vain, and the bodies that see it. A method knows
from which extension it comes.
:::

:::readable MojoGrimoire.Core.fileOfName MojoGrimoire.Core.Program.orphansOf MojoGrimoire.Core.seesDecorator MojoGrimoire.Core.seesExtensions MojoGrimoire.Core.Program.functionOrigins MojoGrimoire.Core.Program.sightOf MojoGrimoire.Core.Program.sees
*Definition: seeing an extension.* A body finds the members of an extension only when it
sees the extension. That depends on the file of the body, and on the
imports that stand in the body itself. An extension that stands in the file of neither the struct nor a
trait, nor in one that these import with `*`, does not give that trait. A function that is declared in another one
sees what that one sees, and an expression at file scope sees what its file does.
:::

:::readable MojoGrimoire.Core.usedConstant MojoGrimoire.Core.Program.constantExtension?
*Definition: whose constant it is.* Two extensions may each declare a constant of one name. A body reads the first that it
sees, so two files may read different ones.
:::

:::readable MojoGrimoire.Core.unseenMark MojoGrimoire.Core.withUnseen MojoGrimoire.Core.unseenIn MojoGrimoire.Core.unseenName MojoGrimoire.Core.Program.hiding
*Rule: members that the language calls.* A subscript, a call of a value, `with`, an in-place operator, a conversion or an
initializer uses a member of an extension only where the body sees the extension. Elsewhere it is an error, or uses the
struct's own member, as if the extension did not exist.
:::

:::readable MojoGrimoire.Core.Program.methodOrigins MojoGrimoire.Core.Program.ownMethods MojoGrimoire.Core.Program.withOwnInits
*Definition: own methods.* The methods and the initializers that a struct declares
itself are told apart from those that its extensions add. Leaving a `with`, for
example, looks at its own `__exit__` alone, and only its own initializers can
repeat the one of `@fieldwise_init`.
:::

:::readable MojoGrimoire.Core.operationTraits MojoGrimoire.Core.Program.withGiven MojoGrimoire.Core.Program.isGiven MojoGrimoire.Core.Program.holdsGiven MojoGrimoire.Core.Program.isWitness
*Rule: traits that an extension gives.* A function such as `len` or `print`
that asks for a trait of its argument takes a value whose struct has that trait from an
extension. A value that holds such a struct, such as a list of it, does
not get a trait by that, so the list can be neither printed nor compared. Only a method of the struct itself, or of an extension that lists
a trait, can be the one that a trait asks for.
:::

```pins

MojoGrimoire.Core.extensionDecorator 10556946531656206040

MojoGrimoire.Core.extendsDecorator 7742527120890706354

MojoGrimoire.Core.extensionIn 13905006235546055782

MojoGrimoire.Core.Program.extensionOf 9856258473275427638

MojoGrimoire.Core.Extension 1055837572524838779

MojoGrimoire.Core.Program.extensions 15015990243962667687

MojoGrimoire.Core.Program.extensionsOf 15535328700999112916

MojoGrimoire.Core.fileOfName 3157578427737304814

MojoGrimoire.Core.Program.orphansOf 12865555544924255089

MojoGrimoire.Core.Program.sees 8897354306647177043

MojoGrimoire.Core.Program.methodOrigins 14901467958842897891

MojoGrimoire.Core.Program.ownMethods 9744599568716252322

MojoGrimoire.Core.Program.withOwnInits 12223535594011853493

MojoGrimoire.Core.operationTraits 11031038620133822124

MojoGrimoire.Core.Program.withGiven 1097878221618333776

MojoGrimoire.Core.Program.isGiven 6687797179587383195

MojoGrimoire.Core.Program.holdsGiven 13865478622133083553

MojoGrimoire.Core.Program.isWitness 16870106939745527373

MojoGrimoire.Core.seesDecorator 2826638469048076470

MojoGrimoire.Core.seesExtensions 495612666184054527

MojoGrimoire.Core.Program.functionOrigins 2820009208124370795

MojoGrimoire.Core.Program.sightOf 1943068292219612922

MojoGrimoire.Core.usedConstant 8925252066489411838

MojoGrimoire.Core.Program.constantExtension? 3239203956340405981

MojoGrimoire.Core.unseenMark 15906235326653466394

MojoGrimoire.Core.withUnseen 12968085018902040772

MojoGrimoire.Core.unseenIn 6695241513659227023

MojoGrimoire.Core.unseenName 12840338743508597922

MojoGrimoire.Core.Program.hiding 484733305084499856

MojoGrimoire.Core.Program.decoratorsAt 5092363443074291436

```
