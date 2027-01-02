import VersoManual
import MojoGrimoire.Parse.CallForms
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The forms of an argument" =>

:::moduleDocs
:::

An argument may be asked for more than once: with no type expected of it, to find
what the callee's name stands for, and then for the parameter that it is passed to.
Its *forms* are what it is in each case. What the argument holds is the same in all of them.

:::readable MojoGrimoire.Parse.Forms MojoGrimoire.Parse.OwnForms MojoGrimoire.Parse.OwnForms.fixed
*Definition: the forms of an expression.* An expression has a form for each type that may be
expected of it, one for each parameter that it may be passed to, and one as the argument of
the built-in `len`. Its own forms are those from before the expected type converts it, and only a
literal with no type written has one of its own for `len`. Most expressions have the same own form
whatever is expected.
:::

:::readable MojoGrimoire.Parse.Forms.list MojoGrimoire.Parse.Forms.args MojoGrimoire.Parse.Forms.argsWith
*Definition: the forms of several arguments.* Each takes the type or the parameter at its
position, and no type is expected past their end. Where several declarations have the
callee's name, an argument whose form is known from the choice among them keeps it.
:::

:::readable MojoGrimoire.Parse.readsExpected MojoGrimoire.Parse.usesStart
*Definition: what the expected type changes.* The type expected of a call changes its
own form only where its name stands for no function, as for a tuple, a conditional, braces or a
member `.c`. It changes what an expression holds only where the expression, or an argument
directly in it, starts with `.c`.
:::

:::readable MojoGrimoire.Parse.TyEnv.calledForms
*Definition: a call from the forms of its arguments.* The name of the callee says what the call is, in this
order: the type of a value, a call of a bound name, a tuple, a template text, a conditional,
braces, a member `.c`, a call of a variable that can be called, a conversion, and a step of an iterator.
Any other name is one of a function or a struct. Of several declarations, the one that fits the
arguments best is called, of a generic one the instance that they name, and defaults fill
the arguments left out. The arguments are passed to the parameters of what is called. Those
of `range`, `len` and `print` follow the rules of *Type inference in expressions*.
:::

```pins
MojoGrimoire.Parse.Forms 15088872650713311060

MojoGrimoire.Parse.OwnForms 14397475396551731129

MojoGrimoire.Parse.OwnForms.fixed 2000347018535257424

MojoGrimoire.Parse.Forms.list 6331045409685900028

MojoGrimoire.Parse.Forms.args 1395898019441580233

MojoGrimoire.Parse.Forms.argsWith 5876777542764253353

MojoGrimoire.Parse.readsExpected 16942342437773310644

MojoGrimoire.Parse.usesStart 4002556432899319522

MojoGrimoire.Parse.TyEnv.calledForms 8816587941495152200
```
