import VersoManual
import MojoGrimoire.Parse.Extensions
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The extensions of a file" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.ExtensionParts MojoGrimoire.Parse.extensionParts MojoGrimoire.Parse.StructNames MojoGrimoire.Parse.structNamesOf MojoGrimoire.Parse.takenDefaults MojoGrimoire.Parse.FoundExtension MojoGrimoire.Parse.headName MojoGrimoire.Parse.findExtension MojoGrimoire.Parse.findExtensions MojoGrimoire.Parse.FoundExtension.structAt
*Definition: the target of an extension.* `__extension N:` extends the struct, the enum or the union
that `N` means in the file of the extension. A name that means anything else, such as a trait, a function,
a constant or another name of a struct, is unknown as the name of a struct.
:::

:::readable MojoGrimoire.Parse.FoundExtension.isLost
*Rule: a struct under another name.* With `from a import P as Q`, the members of
`__extension Q:` are checked, but no use ever finds them.
:::

:::readable MojoGrimoire.Parse.FoundExtension.block MojoGrimoire.Parse.joinedMember
*Rule: bare names in an extension.* In the signatures, the default values and the
bodies of its members, a bare name that is no local name means a member of this extension
or a parameter of the struct, before anything of the file. So a method can call its
neighbour `f` as `f(self)`, and a member called `print` hides the function. The fields and
members of the struct itself, and those of its other extensions, are unknown without
`self.` or `Self.`. This differs from a struct, where a bare name is never a member.
:::

:::readable MojoGrimoire.Parse.lineAbove MojoGrimoire.Parse.shapeError MojoGrimoire.Parse.bodyErrors MojoGrimoire.Parse.takenMembers
*Rule: names that clash.* Methods with one name are overloads of each other, whether
they stand in the struct or in extensions, and two with the same signature are no
error until a call fits both. Any other member that has the name of a field, a
member or a parameter of the struct, or of an earlier member of the same extension, is a duplicate. A
constant and a method in two different extensions are no error. A constant with the name of a parameter of a type of the
library is a duplicate too, and its uses still find it. Brackets after the name of the struct
and lines that declare no member are errors. So are a decorator above an extension, an empty entry in its list of traits, a body without a line, and a
method on the line of the `:`.
:::

:::readable MojoGrimoire.Parse.namesTrait MojoGrimoire.Parse.givenTraits MojoGrimoire.Parse.listedTraits MojoGrimoire.Parse.extensionHead MojoGrimoire.Parse.withSight
*Definition: the head of an extension.* The head is the name of the struct, then the
traits, then what is wrong in the body without looking into a member. An extension
gives a trait only when it stands in the file of the struct or in that of the trait, or in one that
one of these imports with `*`. The list takes traits and compositions of them. A struct, a `not` and a message are
errors in it.
:::

:::readable MojoGrimoire.Parse.withExtensions MojoGrimoire.Parse.turnsOf
*Rule: the order of the heads.* All heads of the main file are checked at the place
of its first extension: this one, then the others of the same struct, then the
rest, each in the order of the text.
:::

```pins

MojoGrimoire.Parse.ExtensionParts 7722691247064027090

MojoGrimoire.Parse.extensionParts 5135531103665051568

MojoGrimoire.Parse.StructNames 12027370758655317929

MojoGrimoire.Parse.structNamesOf 3786902415403313429

MojoGrimoire.Parse.takenDefaults 9992491874662792250

MojoGrimoire.Parse.FoundExtension 11793101501451763879

MojoGrimoire.Parse.headName 16069146164725672074

MojoGrimoire.Parse.findExtension 438964874824569572

MojoGrimoire.Parse.findExtensions 3653795375158607417

MojoGrimoire.Parse.FoundExtension.structAt 7521321966185976811

MojoGrimoire.Parse.FoundExtension.isLost 9725839894450849787

MojoGrimoire.Parse.FoundExtension.block 6736895896377542011

MojoGrimoire.Parse.joinedMember 12281081177775149432

MojoGrimoire.Parse.lineAbove 8310048742050204216

MojoGrimoire.Parse.shapeError 9687335299487465948

MojoGrimoire.Parse.bodyErrors 10338344274731247089

MojoGrimoire.Parse.takenMembers 10994080007259651451

MojoGrimoire.Parse.namesTrait 7316771801563432674

MojoGrimoire.Parse.givenTraits 14590097410490911486

MojoGrimoire.Parse.listedTraits 13630402820489798932

MojoGrimoire.Parse.extensionHead 17792452334780756547

MojoGrimoire.Parse.withSight 16027680031997111334

MojoGrimoire.Parse.withExtensions 13920058190057971955

MojoGrimoire.Parse.turnsOf 2042377239537603905

```
