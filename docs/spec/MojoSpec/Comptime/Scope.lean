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
is first used, or a declaration that still needs arguments in brackets, such
as `Box`. Every other name in a function is a variable of the running program,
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

:::readable MojoGrimoire.Comptime.Slot MojoGrimoire.Comptime.Task MojoGrimoire.Comptime.Env MojoGrimoire.Comptime.Hidden MojoGrimoire.Comptime.Referred MojoGrimoire.Comptime.State MojoGrimoire.Comptime.M MojoGrimoire.Comptime.stubBody MojoGrimoire.Comptime.Slot.owner MojoGrimoire.Comptime.Slot.place MojoGrimoire.Comptime.setBody
*Definition: the state of the expansion.* Expansion turns a program with
compile-time code into one without. It keeps the program as written, the
program that it becomes, the bodies that are still to be read, and what each
constant was found to be. It notes the calls whose receiver has the type of a
parameter, since these take the default values of a trait, and which of several
declarations each call was found to run. A body that is not read yet is one that never ends.
The branches that a `comptime if` does not choose are kept too, since what they
call counts as reached (`flowPart`). For each closure it keeps the variables
that the closure refers to.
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

:::readable MojoGrimoire.Comptime.declareCheck MojoGrimoire.Comptime.setTurn MojoGrimoire.Comptime.isCheck MojoGrimoire.Comptime.noting
*Definition: checks.* What compile-time code requires is checked in functions of
their own, each with a turn. An error in one of them stands at the declaration
with the code. The checks that a signature or a field needs are
noted with it.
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
known by its literal.
:::

:::readable MojoGrimoire.Comptime.boundedType MojoGrimoire.Comptime.addExtra MojoGrimoire.Comptime.takeExtra
*Definition: archetypes.* A type parameter `T: K & L` stands as a type of
which only the bounds are known: it has the members that `K` and `L` promise. A
value of it is copied, moved or destroyed only when a bound says so.
:::

```pins
MojoGrimoire.Comptime.Meaning 3318371817541729146

MojoGrimoire.Comptime.Scope 6902494452411747149

MojoGrimoire.Comptime.Scope.dynamics 8447391553360699254

MojoGrimoire.Comptime.Scope.after 9891685592252611618

MojoGrimoire.Comptime.Slot 2406046419497958735

MojoGrimoire.Comptime.Task 7608495314568406542

MojoGrimoire.Comptime.State 17613773340347834690

MojoGrimoire.Comptime.M 10323409292544954956

MojoGrimoire.Comptime.stubBody 16887421511641601506

MojoGrimoire.Comptime.setBody 3154066961541491113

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

MojoGrimoire.Comptime.symbolFor 16231575112277644186

MojoGrimoire.Comptime.staticString 987384480723446131

MojoGrimoire.Comptime.boundedType 8539687919168789551

MojoGrimoire.Comptime.addExtra 715558979011149559

MojoGrimoire.Comptime.takeExtra 10356770304935716104

MojoGrimoire.Comptime.Slot.owner 9440234507689729329

MojoGrimoire.Comptime.Slot.place 15056738379262088765

MojoGrimoire.Comptime.Meaning.isVariable 3092477614224611538

MojoGrimoire.Comptime.Scope.real 15255053875053893659

MojoGrimoire.Comptime.Env 8933087478708606763

MojoGrimoire.Comptime.Hidden 2836402241142524366

MojoGrimoire.Comptime.Referred 10127931062840668553

MojoGrimoire.Comptime.addMove 334508306560860616

MojoGrimoire.Comptime.isStaticString 2492927559524165354
MojoGrimoire.Comptime.declareCheck 1094408166077422075

MojoGrimoire.Comptime.setTurn 14610038973904638758

MojoGrimoire.Comptime.isCheck 13964032773667418618

MojoGrimoire.Comptime.noting 10123159192126742425
```
