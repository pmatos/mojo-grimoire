import VersoManual
import MojoGrimoire.Comptime.LibraryMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Uses of members of the library's types" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.State.seesExtension MojoGrimoire.Comptime.State.inSight MojoGrimoire.Comptime.State.libraryDecls MojoGrimoire.Comptime.extendedAt MojoGrimoire.Comptime.typeArguments
*Definition: the members that a value has from extensions.* A value of a type of the library has the members of the extensions of that
type that the body sees, with its own type for `Self`. So has the type itself, also in parentheses, as in `(List[Int]).one()`.
:::

:::readable MojoGrimoire.Comptime.State.bracketsOf MojoGrimoire.Comptime.takesArguments MojoGrimoire.Comptime.State.textMethods MojoGrimoire.Comptime.ownForms MojoGrimoire.Comptime.ownTakes MojoGrimoire.Comptime.extendedCall? MojoGrimoire.Comptime.extendedConstant? MojoGrimoire.Comptime.libraryPlace MojoGrimoire.Comptime.extendedInit? MojoGrimoire.Comptime.libraryMembers
*Rule: the type's own members.* Where the type has a method of the same name itself, a call goes to the
one that takes its arguments, and is ambiguous when both do. A struct of the library that is written in Mojo takes
them by the types of its parameters too, and any other by their number and names. An initializer that an extension adds is
used where it takes the arguments. It goes before an initializer of the type that takes any values, so
`String(True)` runs one with the parameter `a: Bool`, but a number made of a literal, as in `Int(3)`, keeps the type's own.
When one extension adds a constant and another a method of the same name, the first that the body sees is found.
:::

:::readable MojoGrimoire.Comptime.setsLibraryFields
*Limit.* An initializer that an extension gives a struct of the library written in Mojo, such as `ComplexSIMD`, and that sets the
fields one by one, as in `self.re = 1`, is outside this semantics. One that assigns `self` is not.
:::

:::readable MojoGrimoire.Comptime.witnessName MojoGrimoire.Comptime.withLibraryWitnesses
*Rule: calls through a trait.* When an extension gives `List` a trait, a call through a type parameter with that trait runs the method that
meets the requirement, also when a body that is reached so does not see the extension.
:::

:::readable MojoGrimoire.Comptime.bracketCall MojoGrimoire.Comptime.placeArgument
*Convention.* Such a call is one of the function that the member is, with the value as its first argument.
:::

```pins

MojoGrimoire.Comptime.ownForms 10305348455090776528

MojoGrimoire.Comptime.setsLibraryFields 5090441046094297382

MojoGrimoire.Comptime.State.bracketsOf 4442541901477868284

MojoGrimoire.Comptime.State.libraryDecls 14115747475009937811

MojoGrimoire.Comptime.extendedAt 6133458466259741712

MojoGrimoire.Comptime.typeArguments 14254951610459690

MojoGrimoire.Comptime.takesArguments 8848458489619282906

MojoGrimoire.Comptime.ownTakes 5493527935576724458

MojoGrimoire.Comptime.extendedCall? 6712719671024478088

MojoGrimoire.Comptime.extendedConstant? 15242594043865018694

MojoGrimoire.Comptime.libraryPlace 14555598793955073247

MojoGrimoire.Comptime.extendedInit? 14027865307192731197

MojoGrimoire.Comptime.libraryMembers 15240271376740961099

MojoGrimoire.Comptime.bracketCall 12301290656807355364

MojoGrimoire.Comptime.placeArgument 6279057756395057167

MojoGrimoire.Comptime.State.seesExtension 12303644203696098374

MojoGrimoire.Comptime.State.inSight 3702811579350080063

MojoGrimoire.Comptime.witnessName 2885528256509431772

MojoGrimoire.Comptime.withLibraryWitnesses 4231305594380736795

MojoGrimoire.Comptime.State.textMethods 15811129469447877873

```
