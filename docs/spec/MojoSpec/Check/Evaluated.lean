import VersoManual
import MojoGrimoire.Check.Evaluated
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Evaluated`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Functions that Mojo evaluates itself: readable blocks" =>

:::moduleDocs
:::

A function with `@always_inline("builtin")` is one whose calls Mojo evaluates
itself, without a call. It may do only what a processor does without a branch.

:::readable MojoGrimoire.Check.Evaluated MojoGrimoire.Check.isEvaluated MojoGrimoire.Check.evaluatedType
*Definition: evaluated functions.* A function, a method or an initializer with
`@always_inline("builtin")` is evaluated by Mojo itself. In its body the types of the
parameters and of the variables so far are known.

```grammar MojoGrimoire.Check.Evaluated
v
prog  P
vars  (x:\tau)^*
```

Its parameters, its result and its variables fit in registers: they have a type that a
transfer leaves in place (`keptByTransfer`), $`\mathsf{None}` or a string literal's.
:::

:::readable MojoGrimoire.Check.Evaluated.typeOf MojoGrimoire.Check.Evaluated.operates MojoGrimoire.Check.signatureOnly MojoGrimoire.Check.steadyVectorOp MojoGrimoire.Check.holdsChecks
*Definition: the operands of an evaluated body.* The type of an operand is read off
its form: a comparison and a logical operator give $`\mathsf{Bool}`, a number type's
conversion gives that type, and arithmetic the type of the operand that is no integer
literal. An operator on a struct can be evaluated when the method that it calls is
itself an evaluated one. Every operator on vectors but `//`, `%` and `**` can be. A
parameter in brackets stands for a declaration whose body is not known. A call that only
says when the checks of compile-time code are due does nothing in a run (`holdsChecks`).
:::

:::readable MojoGrimoire.Check.Evaluated.place MojoGrimoire.Check.Evaluated.expr MojoGrimoire.Check.Evaluated.exprs
*Rule: evaluated expressions.* Mojo evaluates these itself:

- a literal of an integer or of $`\mathsf{Bool}`, a variable, and a field of what it
  evaluates, but no element;
- a conversion $`T(e)` of an integer literal, or of a value that has the type $`T`,
  a number type;
- `-`, `+`, `~` and `not`; comparisons, `and` and `or`; `+`, `-`, `*`, the
  bit operators and shifts; `/` unless both sides are of type $`\mathsf{Int}`; and
  `//`, `%` and `**` between two integer literals;
- a call of a function, a method or an initializer that is evaluated too;
- an index of `__mlir_type.index`, its number, and an operation on indices but `maxs`, `maxu`, `mins`, `minu`, `shru`
  and `sizeof`;
- a conditional expression, and what stands for `None`.
:::

:::readable MojoGrimoire.Check.Evaluated.block
*Rule: evaluated statements.* A body is a list of declarations of variables,
assignments, expressions, `pass` and a `return`, each of evaluated expressions.
What follows the first `return` does not count. An `if` stands here for a
conditional expression that has been lowered. One that the program writes is an
error of its own (`unfitBody`).
:::

:::readable MojoGrimoire.Check.calledBodies MojoGrimoire.Check.placeBodies MojoGrimoire.Check.listBodies MojoGrimoire.Check.blockBodies MojoGrimoire.Check.evaluatedBodies MojoGrimoire.Check.leadsTo
*Definition: what evaluated functions call.* The bodies that a body calls are those
of its functions, methods and initializers (`calleeBody`). One body leads to another
through any number of such calls, of evaluated functions alone.
:::

:::readable MojoGrimoire.Check.checkEvaluated
*Rule: evaluated functions.* A function with `@always_inline("builtin")` borrows its
parameters, or has them as `out`; its types fit in registers; it does not raise, and
its end is not reached where a result is due; and its body is one that Mojo can
evaluate. Otherwise it is `invalidDecorator`, whether or not anything calls it, after
the other errors of its body. A function that leads to itself is
`inlinedRecursion`.
:::

```pins
MojoGrimoire.Check.Evaluated 3954372025413154170

MojoGrimoire.Check.isEvaluated 15049996444101878248

MojoGrimoire.Check.evaluatedType 14355299522715352630

MojoGrimoire.Check.Evaluated.typeOf 492055305132076016

MojoGrimoire.Check.Evaluated.operates 17491297035222848831

MojoGrimoire.Check.signatureOnly 7283396713294570727

MojoGrimoire.Check.steadyVectorOp 3410273665297946674

MojoGrimoire.Check.Evaluated.place 2565229761241084623

MojoGrimoire.Check.Evaluated.expr 12634425736937856119

MojoGrimoire.Check.Evaluated.exprs 15190497765244807172

MojoGrimoire.Check.Evaluated.block 7143508210696782797

MojoGrimoire.Check.calledBodies 585765411916569094

MojoGrimoire.Check.placeBodies 10660420593314858674

MojoGrimoire.Check.listBodies 13654168509720373534

MojoGrimoire.Check.blockBodies 15747376862232141780

MojoGrimoire.Check.evaluatedBodies 6971271904029167069

MojoGrimoire.Check.leadsTo 15209424395013309927

MojoGrimoire.Check.checkEvaluated 17851332708037765414

MojoGrimoire.Check.holdsChecks 1173852878820362362
```
