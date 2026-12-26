import VersoManual
import MojoGrimoire.Interp.Release
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Interp.Release`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Releases around expressions: readable blocks" =>

:::moduleDocs
:::

An expression can release places at several points during its evaluation.

:::readable MojoGrimoire.Interp.evalReleased
*Definition: releases around an operation.* An expression that is no call
or method call may hold places that die once its operands are read, before
it runs, places that die once it is done, and places that die after the
temporaries it borrows end. A copy of a place, with or without `.copy()`, first locates its source, which evaluates
the indices in it and runs any call that returns a reference to it, then runs
the first group, reads the source, and runs the second and third groups. If
locating the source raises, the first group does not run. Every other
expression reads
itself first and then runs all three groups in that order. A copy whose
value nothing uses is destroyed between the second group and the third.
:::

:::readable MojoGrimoire.Interp.givingWay
*Definition: a value that gives way.* What an operation that may raise replaces dies when the
operation is done, before the value that its reference names is copied. When it raises, the
old value stays.
:::

:::readable MojoGrimoire.Interp.callTemps MojoGrimoire.Interp.lateDrops MojoGrimoire.Interp.finishCall
*Releases on return from a call.* Each explicit argument may fill hidden
places that live until the call returns. Their order in that argument
is the order in which the places are filled. A place that holds the list of
a literal that a view shows is filled once every argument is evaluated. A call through a function
value uses the same rule as a direct call. The callee and the receiver
are separate from the explicit arguments.

On return, release the places that die at that point. If the result is
discarded, destroy it next. Then destroy argument temporaries and hidden
places in reverse creation order. A call that writes back the
temporaries of subscripts read late passed `mut` then releases the places
that die after it, which a call releases after it returns otherwise
(`lateDrops`), and writes those temporaries back last.
:::

:::readable MojoGrimoire.Interp.callTurned MojoGrimoire.Interp.finishRaised MojoGrimoire.Interp.callEnds
*Calls whose arguments have turns.* The callee binds its parameters, and
destroys them, in the order of its declaration, whatever the order of the
arguments. The caller releases what the arguments made in the order of the
text (`callTurned`).

*Releases when the callee raises.* When the body of the callee raises,
the call still releases what its normal end would: the places that die
at it, then its argument temporaries and hidden places in reverse
creation order, then the places that die after it, and the places that
die once its result is used. The call is recorded as the one whose
callee raised, so the statement it tops can release what dies right
after it (`unwindStep`).
:::

:::readable MojoGrimoire.Interp.nothingAt
*Rule: destroying a value that is not there.* A place in memory of the
program's own may hold no value yet. A value of a type that needs nothing at its
end can be destroyed there all the same. For any other type the model gives
no meaning.
:::

:::readable MojoGrimoire.Interp.endElements MojoGrimoire.Interp.endsQuietly
*Definition: the end of a list's elements.* The elements of a list end in
order. They are of one type. Nothing happens at the end of a number, a
$`\mathsf{Bool}`, a string or a function, so when every element holds
a value and the first is one of these, its end stands for the end of them
all.
:::

```pins
MojoGrimoire.Interp.endElements 15802224484741503430

MojoGrimoire.Interp.endsQuietly 12723975380905412704

MojoGrimoire.Interp.callEnds 6164521095780710753

MojoGrimoire.Interp.finishRaised 5947175912652410346

MojoGrimoire.Interp.finishCall 1804242628859740382

MojoGrimoire.Interp.callTemps 686839634590284241

MojoGrimoire.Interp.evalReleased 2552638823830708653

MojoGrimoire.Interp.lateDrops 17990633783805464721

MojoGrimoire.Interp.callTurned 1408026094000202581

MojoGrimoire.Interp.nothingAt 8917311347939523632

MojoGrimoire.Interp.givingWay 4471141559562894592
```
