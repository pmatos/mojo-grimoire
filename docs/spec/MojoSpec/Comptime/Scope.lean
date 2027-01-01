import VersoManual
import MojoGrimoire.Comptime.Scope
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Meaning MojoGrimoire.Comptime.Meaning.isVariable
*Definition: meanings.* A name of compile-time code stands for a value with
its type, a type, a combination of traits, a constant that is computed when it
is first used, a declaration that still needs arguments in brackets, such
as `Box` or `P[3, _]`, with the values that its parameters have so far, or
`reflect[T]` and what it can be asked. A parameter `*Ts` stands for several types,
and `*a: *Ts` for as many arguments. Every other name in a function is a variable of the running program,
which is $`\mathsf{dynamic}`. In a function inside another, a variable that it
captures is $`\mathsf{held}` by the closure or its caller, and any other
variable around it is $`\mathsf{uncaptured}`.
:::

:::readable MojoGrimoire.Comptime.Scope MojoGrimoire.Comptime.Scope.real MojoGrimoire.Comptime.Scope.dynamics MojoGrimoire.Comptime.Scope.after
*Definition: scopes.* The meaning of an expression depends on the names in
scope, the types of the variables around it, the claims that are known to
hold there, and whether it is itself computed at compile time. If it is, it may
use no variable of the running program.
:::

:::readable MojoGrimoire.Comptime.Slot MojoGrimoire.Comptime.Task MojoGrimoire.Comptime.Env MojoGrimoire.Comptime.Hidden MojoGrimoire.Comptime.Referred MojoGrimoire.Comptime.Unread MojoGrimoire.Comptime.State MojoGrimoire.Comptime.M MojoGrimoire.Comptime.stubBody
*Definition: the state of the expansion.* Expansion turns a program with
compile-time code into one without. It keeps the program as written, the
program that it becomes, the bodies that are still to be read, and what each
constant was found to be. It notes the calls whose receiver has the type of a
parameter, since these take the default values of a trait, and which of several
declarations each call was found to run. A body that is not read yet is one that never ends.
The branches that a `comptime if` does not choose are kept too, since what they
call counts as reached (`flowPart`). For each closure it keeps the variables
that the closure refers to. It knows whether a call is choosing among several declarations.
It notes what only a claim gives a type, and in which blocks which claims hold.
It keeps the signatures that wait until something needs them, each with its error when it has one.
:::

:::readable MojoGrimoire.Comptime.Stop MojoGrimoire.Comptime.reject MojoGrimoire.Comptime.outside MojoGrimoire.Comptime.freshName
*Definition: why expansion stops.* A program is rejected for an error in a
function, or it holds a construct that this specification does not cover.
:::

:::readable MojoGrimoire.Comptime.erroneous MojoGrimoire.Comptime.marked MojoGrimoire.Comptime.caught MojoGrimoire.Comptime.unmarked MojoGrimoire.Comptime.markIn?
*Definition: marks of errors.* Where declarations are checked for all
values of their parameters, an error of compile-time code takes its turn among
the other errors of the program. It stands in the program as a name that
nothing declares, and is the error reported when that name is the first one
found.
:::

:::readable MojoGrimoire.Comptime.addMove
*Rule: moves through a reference.* A variable can only be moved away by its own
name. To move it by a name that refers to it is an error, unless its type is
trivial.
:::

:::readable MojoGrimoire.Comptime.State.table MojoGrimoire.Comptime.unknownNorm MojoGrimoire.Comptime.symbolFor MojoGrimoire.Comptime.staticString
*Definition: unknown values.* A parameter whose value is not known stands as
a call of a function of its own, `value()`, which gives a value of the
parameter's type. Two unknown values with one normal form are the same call. A
string literal known at compile time is a `StaticString`.
:::

:::readable MojoGrimoire.Comptime.isStaticString
*A literal of a declared type.* A constant or a parameter of the type `StaticString` is
known by its literal. One whose value is not known has the type of any other
`StaticString`.
:::

:::readable MojoGrimoire.Comptime.boundedType
*Definition: archetypes.* A type parameter `T: K & L` stands as a type of
which only the bounds are known: it has the members that `K` and `L` promise. A
value of it is copied, moved or destroyed only when a bound says so. It is made
as the initializers say that `K` and `L` ask for, and with no argument when a
bound is `Defaultable`. Where `K` and `L` ask for methods of one name with other
types of parameters, it has them all.
:::

:::readable MojoGrimoire.Comptime.addExtra MojoGrimoire.Comptime.takeExtra
*Definition: checks beside a statement.* A statement whose types depend on
parameters can bring statements of its own, which only check what it says and
stand before it.
:::

```pins
MojoGrimoire.Comptime.Unread 12739911420557885590

MojoGrimoire.Comptime.boundedType 14125065862314160906

MojoGrimoire.Comptime.Meaning 1568578513846632147

MojoGrimoire.Comptime.Scope 16727253774945025411

MojoGrimoire.Comptime.Scope.dynamics 8447391553360699254

MojoGrimoire.Comptime.Scope.after 9891685592252611618

MojoGrimoire.Comptime.Slot 2406046419497958735

MojoGrimoire.Comptime.Task 7608495314568406542

MojoGrimoire.Comptime.State 17389414212242590144

MojoGrimoire.Comptime.M 10323409292544954956

MojoGrimoire.Comptime.stubBody 7156809465459939583

MojoGrimoire.Comptime.Stop 6645912755175789973

MojoGrimoire.Comptime.reject 15482828009412130522

MojoGrimoire.Comptime.outside 9647639892279065890

MojoGrimoire.Comptime.freshName 14007954391383760398

MojoGrimoire.Comptime.erroneous 2762114916888286609

MojoGrimoire.Comptime.marked 17567583268410997368

MojoGrimoire.Comptime.caught 14858946255744907168

MojoGrimoire.Comptime.unmarked 1773313991697702806

MojoGrimoire.Comptime.markIn? 931305280952561744

MojoGrimoire.Comptime.State.table 17338511939829355688

MojoGrimoire.Comptime.unknownNorm 326316939614879340

MojoGrimoire.Comptime.symbolFor 14457192702061958090

MojoGrimoire.Comptime.staticString 987384480723446131

MojoGrimoire.Comptime.addExtra 715558979011149559

MojoGrimoire.Comptime.takeExtra 10356770304935716104

MojoGrimoire.Comptime.Meaning.isVariable 3092477614224611538

MojoGrimoire.Comptime.Scope.real 15255053875053893659

MojoGrimoire.Comptime.Env 8933087478708606763

MojoGrimoire.Comptime.Hidden 2836402241142524366

MojoGrimoire.Comptime.Referred 10127931062840668553

MojoGrimoire.Comptime.addMove 334508306560860616

MojoGrimoire.Comptime.isStaticString 2492927559524165354
```
