import VersoManual
import MojoGrimoire.Comptime.Members
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The members that a trait asks for: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.preludeType? MojoGrimoire.Comptime.writtenType MojoGrimoire.Comptime.settledType MojoGrimoire.Comptime.typeIn
*Definition: the type that a member is.* In a struct, `Self.E` is the type that
the struct gives its member `E`, or that one of its traits gives it. In a trait
and for a type parameter it is that type only where the trait writes `E`
without a bound, as in `comptime E = Int`: then every struct has the same.
:::

:::readable MojoGrimoire.Comptime.traitsIn MojoGrimoire.Comptime.memberBounds MojoGrimoire.Comptime.traitAndParents
*Definition: associated types.* A member `comptime E: K & L` is a type with the
traits `K` and `L`. A function type that is not `thin` is such a trait. A constant of the file may stand for traits joined by `&`,
there and in the list of what a trait or a struct conforms to. A member
`comptime k: Int` is a value of the type `Int`.
:::

:::readable MojoGrimoire.Comptime.plainSignature MojoGrimoire.Comptime.signature? MojoGrimoire.Comptime.methodKey MojoGrimoire.Comptime.openMethods MojoGrimoire.Comptime.takingMethods MojoGrimoire.Comptime.seenIn
*Definition: methods with open types.* A method of a trait is open when its
signature names a member of `Self`, holds `Self` inside another type, has an expression in
the place of a type, or has parameters in brackets. What such a method is depends on the type that has
the trait.
:::

:::readable MojoGrimoire.Comptime.isWordPart MojoGrimoire.Comptime.nameWords MojoGrimoire.Comptime.namesConstant
*Definition: a method whose signature names a constant.* Such a method of a trait is compared
with the one of a struct only when the value of the constant is known. A name between backticks is one
word: the type ``List[`my box`]`` names no constant `box`.
:::

```pins
MojoGrimoire.Comptime.preludeType? 2670369606822006200

MojoGrimoire.Comptime.writtenType 16645999583005569827

MojoGrimoire.Comptime.settledType 10504745173822976338

MojoGrimoire.Comptime.traitsIn 12629043869405416121

MojoGrimoire.Comptime.memberBounds 4103574645642412449

MojoGrimoire.Comptime.plainSignature 1550264480107232065

MojoGrimoire.Comptime.signature? 11374485088318994690

MojoGrimoire.Comptime.methodKey 7611781410147006734

MojoGrimoire.Comptime.openMethods 6598687959069139196

MojoGrimoire.Comptime.takingMethods 2719559941430992217

MojoGrimoire.Comptime.typeIn 15414859961080277099

MojoGrimoire.Comptime.traitAndParents 12467438351792946777

MojoGrimoire.Comptime.namesConstant 14089913558545399020

MojoGrimoire.Comptime.seenIn 10801904566751781573

MojoGrimoire.Comptime.isWordPart 14900517087302062388

MojoGrimoire.Comptime.nameWords 16539726948419933458
```
