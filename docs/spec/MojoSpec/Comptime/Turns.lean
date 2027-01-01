import VersoManual
import MojoGrimoire.Comptime.Turns
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Checks of compile-time code and their turns: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.declareCheck MojoGrimoire.Comptime.setTurn MojoGrimoire.Comptime.isCheck MojoGrimoire.Comptime.noting
*Definition: checks.* What compile-time code requires is checked in functions of
their own, each with a turn. An error in one of them stands at the declaration
with the code. The checks that a signature or a field needs are
noted with it.
:::

:::readable MojoGrimoire.Comptime.membersTurn MojoGrimoire.Comptime.atMembers MojoGrimoire.Comptime.wrongBrackets
*Rule: the turn of a method.* The signature and the `where` of a method come with its body, after all functions.
An error in its brackets is reported earlier where something calls a method of its name.
:::

:::readable MojoGrimoire.Comptime.turnInMethod
*Rule: closures in methods.* The body of a closure is looked at where the closure
stands. In a method, that is after the signature of the method.
:::

```pins
MojoGrimoire.Comptime.declareCheck 3018513749191340801

MojoGrimoire.Comptime.setTurn 14610038973904638758

MojoGrimoire.Comptime.isCheck 13964032773667418618

MojoGrimoire.Comptime.noting 10123159192126742425

MojoGrimoire.Comptime.turnInMethod 5845957627028445574

MojoGrimoire.Comptime.membersTurn 4567410753165410866

MojoGrimoire.Comptime.atMembers 14536088908859596944

MojoGrimoire.Comptime.wrongBrackets 17558533472313339639

```
