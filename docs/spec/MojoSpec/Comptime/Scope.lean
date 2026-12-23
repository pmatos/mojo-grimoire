import VersoManual
import MojoGrimoire.Comptime.Scope
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The names of compile time: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Meaning
*Definition: meanings.* A name of compile-time code stands for a value with
its type, a type, a combination of traits, a constant that is computed when it
is first used, or a declaration that still needs arguments in brackets, such
as `Box`. Every other name in a function is a variable of the running program,
which is $`\mathsf{dynamic}`.
:::

:::readable MojoGrimoire.Comptime.Scope MojoGrimoire.Comptime.Scope.dynamics MojoGrimoire.Comptime.Scope.after
*Definition: scopes.* The meaning of an expression depends on the names in
scope, the types of the variables around it, the claims that are known to
hold there, and whether it is itself computed at compile time. If it is, it may
use no variable of the running program.
:::

:::readable MojoGrimoire.Comptime.Slot MojoGrimoire.Comptime.Task MojoGrimoire.Comptime.State MojoGrimoire.Comptime.M MojoGrimoire.Comptime.stubBody MojoGrimoire.Comptime.Slot.owner MojoGrimoire.Comptime.Slot.place MojoGrimoire.Comptime.setBody
*Definition: the state of the expansion.* Expansion turns a program with
compile-time code into one without. It keeps the program as written, the
program that it becomes, the bodies that are still to be read, and what each
constant was found to be. A body that is not read yet is one that never ends.
The branches that a `comptime if` does not choose are kept too, since what they
call counts as reached (`flowPart`).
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

:::readable MojoGrimoire.Comptime.State.table MojoGrimoire.Comptime.unknownNorm MojoGrimoire.Comptime.symbolFor MojoGrimoire.Comptime.staticString
*Definition: unknown values.* A parameter whose value is not known stands as
a call of a function of its own, `value()`, which gives a value of the
parameter's type. Two unknown values with one normal form are the same call. A
string literal known at compile time is a `StaticString`.
:::

:::readable MojoGrimoire.Comptime.boundedType MojoGrimoire.Comptime.addExtra MojoGrimoire.Comptime.takeExtra
*Definition: archetypes.* A type parameter `T: K & L` stands as a type of
which only the bounds are known: it has the members that `K` and `L` promise. A
value of it is copied, moved or destroyed only when a bound says so.
:::

```pins

MojoGrimoire.Comptime.Meaning 3569307212167664591

MojoGrimoire.Comptime.Scope 5032597924150642744

MojoGrimoire.Comptime.Scope.dynamics 751698874081871133

MojoGrimoire.Comptime.Scope.after 3095740525227283634

MojoGrimoire.Comptime.Slot 2406046419497958735

MojoGrimoire.Comptime.Task 11942037222712523510

MojoGrimoire.Comptime.State 17596703267758579573

MojoGrimoire.Comptime.M 9513608282716759592

MojoGrimoire.Comptime.stubBody 4254461102475744144

MojoGrimoire.Comptime.setBody 14309267178727226098

MojoGrimoire.Comptime.Stop 6645912755175789973

MojoGrimoire.Comptime.reject 18143280037392461828

MojoGrimoire.Comptime.outside 5191441769006389971

MojoGrimoire.Comptime.freshName 257437446550062344

MojoGrimoire.Comptime.erroneous 2603871643101276340

MojoGrimoire.Comptime.marked 10787658482837385138

MojoGrimoire.Comptime.caught 10168225496088054660

MojoGrimoire.Comptime.unmarked 5292990181307206304

MojoGrimoire.Comptime.markIn? 12181711052513703019

MojoGrimoire.Comptime.State.table 16260329715704256519

MojoGrimoire.Comptime.unknownNorm 3457076346250687119

MojoGrimoire.Comptime.symbolFor 10666021117320820273

MojoGrimoire.Comptime.staticString 7413883479863408363

MojoGrimoire.Comptime.boundedType 10411134203420991496

MojoGrimoire.Comptime.addExtra 8917798077555372556

MojoGrimoire.Comptime.takeExtra 18009784999788751278

MojoGrimoire.Comptime.Slot.owner 8472253645658382896

MojoGrimoire.Comptime.Slot.place 15757940357710533830
```
