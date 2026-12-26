import VersoManual
import MojoGrimoire.Elab.GivenLast
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values with pointers at their last use" =>

:::moduleDocs
:::

A value that holds a pointer moves into the call or the literal that takes it at its last use,
as any other value does. What the pointer leads to lives until the call is done. With `v = V(Pointer(to=r))`, the call
`v.into()` of a method that owns `self` destroys `v` in the method, and `r` after it.

:::readable MojoGrimoire.Elab.ownedOperands MojoGrimoire.Elab.givenLast
*Rule: a value with a pointer that a call takes.* A variable whose value holds a pointer, and that a call takes last,
for a parameter that owns it, moves into the parameter. When another operand uses the variable too, the parameter gets a
copy, and the variable dies once the call is done. An operand that is read into a register, such as an `Int`, does not count.
:::

:::readable MojoGrimoire.Elab.elementModes
*Rule: a struct made with a pointer.* What a pointer in a new struct leads to lives longer than
the struct, so making the struct does not end it. The elements of any other literal are read once it is made.
:::

:::readable MojoGrimoire.Elab.wrapLiteral
*Definition: literals that end values.* A literal destroys what its elements last use once it is built.
A literal of one element that stands for a single $`\mathsf{Int}` is that element, and ends nothing of its own.
:::

```pins

MojoGrimoire.Elab.wrapLiteral 17085543989112799318
MojoGrimoire.Elab.ownedOperands 14025447154765456862

MojoGrimoire.Elab.givenLast 4860198520042447905

MojoGrimoire.Elab.elementModes 12027341013932060783
```
