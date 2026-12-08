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

:::moduleDocs (fingerprint := "5065445867739834304")
:::

The temporaries that a returned reference may point into.

A call that returns a reference may take a temporary as an origin
argument: an argument that is neither a place nor a call that returns a
reference, such as `T(1)` in `same(T(1))`. Mojo keeps such a temporary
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
reads late is read only once its call's arguments are evaluated.

:::readable MojoGrimoire.Elab.isTempArg MojoGrimoire.Elab.tempParams MojoGrimoire.Elab.Temps MojoGrimoire.Elab.wrapTemp (fingerprint := "126847602197278885")
*Definition: a temporary origin argument.* An argument passed to a
parameter that the callee's origin names is a temporary when it is neither
a place nor a call of a function or a method that returns a reference. A
subscript that Mojo reads late (`lateGetter`) is left as it is: it
is read once its call's arguments are evaluated, and so it is destroyed when
its call returns. An origin temporary gets a hidden variable even if it is
an integer, since the returned reference needs the same live storage.
The `k`th temporary of a body is the place `tempName k`,
and `wrapTemp` replaces the argument with `temp (tempName k) a'`. Here `a'`
is the argument with its own temporaries named, and it records `k` and the
parameter's type.
:::

:::readable MojoGrimoire.Elab.intElemPlace (fingerprint := "6234503553492633299")
*Definition: the element of an $`\mathsf{Int}` in an origin.* Whether a
place is the element of an `Int`, from the types in scope: its outermost
index is into a place of type `Int`. Such an argument is a temporary, one
Mojo keeps alive until the last use of the reference into it, so it is
wrapped as an argument that is no place is.
:::

:::readable MojoGrimoire.Elab.tempPlace MojoGrimoire.Elab.tempExpr MojoGrimoire.Elab.tempArgs (fingerprint := "10738791567673225004")
*Definition: naming the temporaries of an expression.* The walk follows the
order of evaluation: the operands and arguments in order, and inside each
argument before the argument itself. A call or a method call that returns
a reference passes its arguments through `wrapTemp` with the parameters
that `tempParams` gives, from its signature (`refCallee`). Inside a place, the walk
follows its indices in evaluation order. When operations are made explicit, `elabPlace`
schedules cleanup for the point where each index is read.
The temporaries are recorded the last made first, and declared in the order
they are made.
:::

:::readable MojoGrimoire.Elab.tempDecls MojoGrimoire.Elab.withTemps MojoGrimoire.Elab.tempStmt MojoGrimoire.Elab.tempBlock (fingerprint := "9564090376840243417")
*Definition: naming the temporaries of a body.* Each statement is preceded,
in its own block, by the declarations with no value of the hidden variables
of the temporaries in its expressions, in the order they are made. That
includes the condition of an `if` or a `while`. The blocks a statement holds
name their own temporaries. Numbers run on through the body, so that each
hidden variable is declared once. Each declaration kills its slot for
liveness. On each iteration of a loop the body declares its temporaries
again, so that none of them lives across the back edge.
:::
