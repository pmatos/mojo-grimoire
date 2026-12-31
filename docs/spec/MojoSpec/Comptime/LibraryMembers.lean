import VersoManual
import MojoGrimoire.Comptime.LibraryMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Uses of members of the library's types" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.State.libraryDecls MojoGrimoire.Comptime.extendedAt MojoGrimoire.Comptime.typeArguments
*Definition: the members that a value has from extensions.* A value of a type of the library has the members of the extensions of that
type that the body sees, with its own type for `Self`.
:::

:::readable MojoGrimoire.Comptime.takesArguments MojoGrimoire.Comptime.ownTakes MojoGrimoire.Comptime.extendedCall? MojoGrimoire.Comptime.extendedConstant? MojoGrimoire.Comptime.libraryPlace MojoGrimoire.Comptime.extendedInit? MojoGrimoire.Comptime.libraryMembers
*Rule: the type's own members.* Where the type has a method of the same name itself, a call goes to the
one that takes its arguments, and is ambiguous when both do. An initializer that an extension adds is
used where it takes the arguments and is given one by keyword.
:::

:::readable MojoGrimoire.Comptime.bracketCall MojoGrimoire.Comptime.placeArgument
*Convention.* Such a call is one of the function that the member is, with the value as its first argument.
:::

```pins

MojoGrimoire.Comptime.State.libraryDecls 13793030084745556526

MojoGrimoire.Comptime.extendedAt 4720801376266081556

MojoGrimoire.Comptime.typeArguments 14254951610459690

MojoGrimoire.Comptime.takesArguments 8848458489619282906

MojoGrimoire.Comptime.ownTakes 15307904599055111587

MojoGrimoire.Comptime.extendedCall? 9622174302778108294

MojoGrimoire.Comptime.extendedConstant? 12665505904006675247

MojoGrimoire.Comptime.libraryPlace 14555598793955073247

MojoGrimoire.Comptime.extendedInit? 865259461775102571

MojoGrimoire.Comptime.libraryMembers 2260784763432468744

MojoGrimoire.Comptime.bracketCall 12301290656807355364

MojoGrimoire.Comptime.placeArgument 6279057756395057167

```
