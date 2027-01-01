import VersoManual
import MojoGrimoire.Comptime.FreeMembers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Members without a receiver" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.ownerName MojoGrimoire.Comptime.staticCall MojoGrimoire.Comptime.writtenStruct? MojoGrimoire.Comptime.freeMethods MojoGrimoire.Comptime.freeCall? MojoGrimoire.Comptime.freeInit?
*Rule: a call on a value.* A method of an extension whose first parameter does not take the struct can still be called on a value when the
other methods of its name do not fit and that parameter takes the value. An initializer may be a static
method that returns the value.
:::

:::readable MojoGrimoire.Comptime.besideMade?
*Rule: methods that the language makes.* A struct that is `Copyable` has a `copy`, and one that is `Writable` has a
`write_to` and a `write_repr_to`. An extension may declare one too. Then a call of it by name is
ambiguous, and an implicit copy or `print` uses the one of the struct. Without the trait the call
finds the one of the extension.
:::

:::readable MojoGrimoire.Comptime.extendedOperator?
*Rule: operators.* An extension cannot declare the methods of comparisons and of unary and binary operators, so a use of
such an operator is an error too. So is `==` on a struct to which an extension gives `Equatable` when it has no
`__eq__`.
:::

:::readable MojoGrimoire.Comptime.seenMethods MojoGrimoire.Comptime.unseenMember? MojoGrimoire.Comptime.hiddenMember? MojoGrimoire.Comptime.freeMembers
*Rule: a constant and a method of one name.* When one extension declares a constant and another a method of the same name, the
first that the body sees is found. If it is the constant, reading it gives its value and calling it is an error. If it is
the method, reading the name without a call is an error. A method that the body does not see is not there:
`unknownAttribute`.
:::

:::readable MojoGrimoire.Comptime.unseenGetter?
*Rule: a setter without its getter.* Where the body sees a `__setitem__` of the struct and no `__getitem__`, each use of
`s[i]` is a `missingMethod`, though an extension that it does not see may have a getter.
:::

```pins

MojoGrimoire.Comptime.ownerName 13177405807092333551

MojoGrimoire.Comptime.staticCall 3461792783002145466

MojoGrimoire.Comptime.writtenStruct? 6511953667020060468

MojoGrimoire.Comptime.freeMethods 3791094836589237711

MojoGrimoire.Comptime.freeCall? 8935508341891771309

MojoGrimoire.Comptime.freeInit? 2545006111093127117

MojoGrimoire.Comptime.besideMade? 2845085439547540725

MojoGrimoire.Comptime.extendedOperator? 7883223918087596548

MojoGrimoire.Comptime.hiddenMember? 7342813182406283145

MojoGrimoire.Comptime.freeMembers 4268659093707608779

MojoGrimoire.Comptime.seenMethods 2640880282820973402

MojoGrimoire.Comptime.unseenMember? 11063828073804258074

MojoGrimoire.Comptime.unseenGetter? 5812773998242492159

```
