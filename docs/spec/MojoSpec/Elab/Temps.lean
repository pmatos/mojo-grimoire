import VersoManual
import MojoGrimoire.Elab.Temps
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Temps`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Temporaries of returned references: readable blocks" =>

:::moduleDocs
:::

The temporaries that a returned reference may point into.

A call that returns a reference may take a temporary as an origin
argument: an argument that is neither a place nor a call that returns a
reference, such as `T(1)` in `same(T(1))`, or a computed element of an
integer or a range. Mojo keeps such a temporary
alive as it would an unnamed local variable declared where the argument is
evaluated: until the last use of the reference that points into it. It
then destroys it with the other values that die there, as the one declared
last, but when that last use is the call in whose arguments it is made: it
then dies with that call's temporaries, the last made first.

The destruction of values gives each such temporary a hidden
variable of its own (`tempName`), declared with no value right before its
statement, in the same block, and replaces the argument with
`Expr.temp`, which moves the value into it. A statement declares its
hidden variables in the order its temporaries are made, those inside an
argument before the argument's own. Liveness and the drops then treat each
one as a local variable, and a use of a reference into it as a use of it
(`MojoGrimoire.Elab.locSlots`). An index owns its temporary origins until it reads them.
An assignment to an integer element reads the final index after its
right-hand side.
A place's indices are evaluated before the place is read, so a value
whose last use is in one dies there, and a temporary origin argument in
an index is named and dies when the index is read. A subscript that Mojo
reads late is one of these temporaries too: its hidden variable is filled
when its getter is read, once the arguments after it are evaluated, so it
is declared after theirs and dies before them.

:::readable MojoGrimoire.Elab.isTempArg MojoGrimoire.Elab.tempParams MojoGrimoire.Elab.Temps MojoGrimoire.Elab.givenTy MojoGrimoire.Elab.wrapTemp (pin := MojoGrimoire.Check.computedElement)
*Definition: a temporary origin argument.* An argument passed to a
parameter that the callee's origin names is a temporary when it is neither
a place nor a call of a function or a method that returns a reference. A
subscript that Mojo reads late (`lateGetter`) is one too: its getter
fills the hidden variable when the operand is read. An origin temporary
gets a hidden variable even if it is an integer, since the returned
reference needs the same live storage. A `var` origin gets no hidden
variable this way because the callee consumes its argument.
The `k`th temporary of a body is the place `tempName k`,
and `wrapTemp` replaces the argument with `temp (tempName k) a'`. Here `a'`
is the argument with its own temporaries named, and it records `k` and the
parameter's type. In the type of a pointer the origins are those of the argument.
:::

:::readable MojoGrimoire.Elab.intElemPlace (pin := MojoGrimoire.Check.computedElement)
*Definition: a computed element in an origin.* An integer lane and
a range element each supply a temporary to a reference parameter.
If a returned reference points to it, Mojo keeps the temporary alive
until the last use of the reference.
:::

:::readable MojoGrimoire.Elab.valueRootTy MojoGrimoire.Elab.tempPlace MojoGrimoire.Elab.tempExpr MojoGrimoire.Elab.tempArgs MojoGrimoire.Elab.wrapLateGetters MojoGrimoire.Elab.wrapLateGetters_nil
*Definition: naming the temporaries of an expression.* The walk follows the
order of evaluation: the operands and arguments in order, and inside each
argument before the argument itself; a call of a value names those of its
callee before those of its arguments. A call or a method call that returns
a reference passes its arguments through `wrapTemp` with the parameters
that `tempParams` gives, from its signature (`refCallee`). A subscript
that Mojo reads late is named after the arguments after it, since its
getter is called once they are evaluated (`wrapLateGetters`); a call
whose signature has no origin names none (`wrapLateGetters_nil`). Inside a
place, the walk visits the call supplying the location, if any, then
the indices in evaluation order. A call at the root of a place that
returns a value, or a copy or a list literal there, is held in a temporary of its own,
made when the call runs, of the type `valueRootTy` gives: `mk(1).n` is
the field `n` of that temporary. A search of a list is no such call, since
its result is fresh storage of its own. When operations
are made explicit, `elabPlace` schedules cleanup for the point where each
index is read. The temporaries are recorded the last made first, and
declared in the order they are made.
When that type holds pointers, they point to what the call was passed.
:::

:::readable MojoGrimoire.Elab.shownLast
*The lists of literals are made last.* In `f([S(1)], mk())`, whose
parameters are views, the elements of the literal are evaluated before the
call of `mk`, but the list that holds them is made once every argument is
evaluated. So it is the last value made, and it is declared last. Several
such lists are made in the order of the parameters.
:::

:::readable MojoGrimoire.Elab.tempDecls MojoGrimoire.Elab.withTemps MojoGrimoire.Elab.tempStmt MojoGrimoire.Elab.tempBlock
*Definition: naming the temporaries of a body.* Each statement is preceded,
in its own block, by the declarations with no value of the hidden variables
of the temporaries in its expressions, in the order they are made. That
includes the condition of an `if` or a `while`. The blocks a statement holds
name their own temporaries. Numbers run on through the body, so that each
hidden variable is declared once. Each declaration kills its slot for
liveness. On each iteration of a loop the body declares its temporaries
again, so that none of them lives across the back edge.
:::

```pins
MojoGrimoire.Elab.valueRootTy 6146421133336204494

MojoGrimoire.Elab.isTempArg 452870463063557742

MojoGrimoire.Elab.tempParams 11619002517782206806

MojoGrimoire.Elab.Temps 1413253150785387039

MojoGrimoire.Elab.wrapTemp 11784863823954413892

MojoGrimoire.Elab.intElemPlace 10330907777839933515

MojoGrimoire.Elab.tempPlace 11862229850688754584

MojoGrimoire.Elab.tempExpr 12532241221852251139

MojoGrimoire.Elab.tempArgs 13138677414949734228

MojoGrimoire.Elab.tempDecls 8931579115374811654

MojoGrimoire.Elab.withTemps 15160033427945691899

MojoGrimoire.Elab.tempStmt 10345878718632278648

MojoGrimoire.Elab.tempBlock 12782434361860043172

MojoGrimoire.Elab.wrapLateGetters 11397184581297453235

MojoGrimoire.Elab.wrapLateGetters_nil 4288810768146308062

MojoGrimoire.Check.computedElement 5651054008451001870

MojoGrimoire.Elab.shownLast 4010392979976920042

MojoGrimoire.Elab.givenTy 1826950348304326867
```
