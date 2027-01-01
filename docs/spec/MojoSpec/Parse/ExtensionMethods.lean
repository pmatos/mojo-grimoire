import VersoManual
import MojoGrimoire.Parse.ExtensionMethods
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of an extension" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.memberKind MojoGrimoire.Parse.bracketNames MojoGrimoire.Parse.listedNames MojoGrimoire.Parse.atParams MojoGrimoire.Parse.firstIs
*Definition: the members of an extension.* A member is a method, `def`, or a
constant, `comptime`. An extension has no fields.
:::

:::readable MojoGrimoire.Parse.takesNoReceiver MojoGrimoire.Parse.typedOut
*Rule: `self` is not required.* A method of an extension obeys the rules of a function
outside every struct. Its first parameter may be missing, or have another type than the
struct. Then it is called on the type, `P.f()`, and on a value only where that parameter takes the
value. A first parameter without a type is `Self`, whatever its name. An `out`
parameter without a type is a result of type `None`, but in `__init__` it is the
struct.
:::

:::readable MojoGrimoire.Parse.withoutOuterParams
*Rule: an initializer with a parameter in brackets of the struct's name.* It has that parameter from the struct, and
no call gives it.
:::

:::readable MojoGrimoire.Parse.besideCopies
*Rule: initializers that copy or move.* A copy or a move of a value uses the
initializer of the struct itself, never one that an extension adds. Where both
could take `P(copy=p)` or `p^`, the call is ambiguous.
:::

:::readable MojoGrimoire.Parse.splitSelf MojoGrimoire.Parse.hiddenDecorator MojoGrimoire.Parse.named
*Convention.* A method keeps the number of its extension beside its decorators,
under a name that no program can write.
:::

```pins

MojoGrimoire.Parse.memberKind 12294630239749471756

MojoGrimoire.Parse.bracketNames 1560818480144389303

MojoGrimoire.Parse.listedNames 11532504537634065996

MojoGrimoire.Parse.atParams 16176466039664904378

MojoGrimoire.Parse.firstIs 7728844647817656498

MojoGrimoire.Parse.takesNoReceiver 12827982512392886501

MojoGrimoire.Parse.typedOut 12244648457467524427

MojoGrimoire.Parse.withoutOuterParams 8565969203766686738

MojoGrimoire.Parse.besideCopies 15262862025131507451

MojoGrimoire.Parse.splitSelf 14914196710349941718

MojoGrimoire.Parse.hiddenDecorator 12037793551915918456

MojoGrimoire.Parse.named 3326581533237372456

```
