import VersoManual
import MojoGrimoire.Elab.Return
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Return`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The values of a return: readable blocks" =>

:::moduleDocs
:::

The values that `print` and a `return` evaluate, and the helpers that a
return and an assignment share.

:::readable MojoGrimoire.Elab.elabPrintOps MojoGrimoire.Elab.elabPrintArgs
*Definition: the operands of print.* `print` reads its operands once every
operand is evaluated, and a place operand lives until it is done: each
operand is made explicit with the slots live after `print`, those of its
place operands and those that the later operands use live after it. The
places a literal operand reads are read when `print` reads it, so every
other operand keeps the places of the literals before and after it alive
until then, but for the getter of a subscript read late after the
literal, which is called once the literal is built. The places the literal itself reads and no later read
uses die once it is built, before `print` writes; its elements are
evaluated in turn, with what the later operands use and the places of
the operands read late before it live, as the arguments of a subscript
read late are. A
subscript that Mojo reads late calls its getter when `print` reads it, so
it is made explicit with only the slots live once `print` has read its
operands, and those of the subscripts and the literals read after it: what its getter last
uses dies right after the getter, before `print` writes, but
what a reference that it returns points into lives until `print` has
written. Every other
operand keeps the getter's places alive until then, as the places of the
getters before it, and what the later operands use, live as its arguments
are evaluated.
:::

:::readable MojoGrimoire.Elab.refOperands
*Definition: the operands that a call reads by reference.* A call's
operands are its arguments, and a method call's include its receiver; those
that its parameters do not take by value are read where they are, in order.
:::

:::readable MojoGrimoire.Elab.copiedAt MojoGrimoire.Elab.copiedVar
*Definition: a variable that `return` copies.* A variable whose type is copied
by copying its bits and is not register-passable (`bitCopied`) is copied by
`return x`, and then dies. So is a variable whose declared type is a type parameter, and a value
that a `ref` holds, with its parts (`copiedAt`).
A variable of any other type moves out at its last
use instead. In both cases the type must be implicitly copyable: `return x^`
moves any variable.
:::

:::readable MojoGrimoire.Elab.movable
*Definition: a value that can move.* A variable, or a field of one, can move at
its last use unless the variable is hidden, its copy is a bit copy of a struct
that is not register-passable, its declared type is a type parameter, or a copy of
it cannot be told from a move (`quietStructs`). A type that has a move or a copy initializer
of its own moves even when it has no destructor. A value that is not `Deinitable` is copied, so
that its last use does not end it (`lacksBound`).
:::

:::readable MojoGrimoire.Elab.elabReturn
*Definition: the value of a return.* A call that returns a reference is
read once it is done, so the values it points into that the function owns and
does not give to the call live until then, and die then, in the order of the
owned slots. The call is
made one operand, so that they die after it is read, not before it is
made. A `return` of a place transfers the place through the kept slots; a
subscript read late keeps only what its getter's reference points into. A
`return` of a field of a parameter that dies field by field, named
directly or through a reference, copies it, and the field dies once it is
read, and so does a variable the function owns that `return x` copies
(`copiedVar`), outside a function that returns a reference. A field that the cleanup
on the way out assigns before anything reads it moves into the result instead. In an
initializer, the value of `return e` replaces `self`, which is not kept
through it: `self` dies at its last use in $`e`, before what follows it
in $`e` runs.

A cleanup on the way out counts among the later uses. `return x` copies $`x`
when a cleanup still reads it, and $`x` lives on; it transfers $`x` when no
cleanup uses it, or when the first one that does assigns it before reading
it, or copies its bits and destroys it before the cleanup (`copiedVar`). After
`return h.t`, a variable $`h` that no cleanup uses dies before the cleanup
starts.
:::

:::readable MojoGrimoire.Elab.copiesFrom MojoGrimoire.Elab.resultUnread MojoGrimoire.Elab.copyUnread MojoGrimoire.Elab.dyingLast
*Rule: a result that nobody reads.* When a cleanup always leaves another
way, no caller reads the value of the `return` that entered it. A value that
is made dies before the cleanup starts. A copy of a place, or of what a call
returned by reference, is not made at all, unless a last use copies such a
value too (`copiedAt`). A value that `T(copy=x)` makes of a value is made too. In

```
def f() -> W:
    try:
        return W(1)
    finally:
        return W(5)
```

the caller gets `W(5)`, and `W(1)` dies before the cleanup. The type of
a variable that such a `return` names must still be implicitly copyable.
:::

```pins
MojoGrimoire.Elab.elabPrintOps 1823492790335072107

MojoGrimoire.Elab.elabPrintArgs 15955850829101804831

MojoGrimoire.Elab.refOperands 4963611756762969320

MojoGrimoire.Elab.elabReturn 11632533025642592955

MojoGrimoire.Elab.copiedVar 12143123967324468245

MojoGrimoire.Elab.copiesFrom 5953963861725506498

MojoGrimoire.Elab.resultUnread 17921839544706773126

MojoGrimoire.Elab.copyUnread 1529437912094796249

MojoGrimoire.Elab.dyingLast 1645208324149406385

MojoGrimoire.Elab.movable 15533021112514492885

MojoGrimoire.Elab.copiedAt 645965822732411470
```
