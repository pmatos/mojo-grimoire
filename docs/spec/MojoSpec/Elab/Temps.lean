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
reference needs the same live storage. With `all`, so does each borrowed
argument that may stay. A `var` origin gets no hidden
variable this way because the callee consumes its argument.
The `k`th temporary of a body is the place `tempName k`,
and `wrapTemp` replaces the argument with `temp (tempName k) a'`. Here `a'`
is the argument with its own temporaries named, and it records `k` and the
parameter's type. In the type of a pointer the origins are those of the argument.
:::

:::readable MojoGrimoire.Elab.endsHere MojoGrimoire.Elab.keepsStmt MojoGrimoire.Elab.keepsBlock MojoGrimoire.Elab.showsEnd MojoGrimoire.Elab.keptTy MojoGrimoire.Elab.operandTemps MojoGrimoire.Elab.printTemps MojoGrimoire.Elab.tempUnused
*Definition: the temporaries that may stay.* When a statement, or one after it
in its block, holds a call that never returns, its temporaries can live longer
than their operations (`keepBlock`). So each borrowed argument of the
statement that is a temporary gets a hidden variable too, when the program can
see its end: when its type is a struct, or an array or a list of such values.
The same holds for the value that a statement leaves unused, as in
`_ = T(1)`, and always when the end of that value is a use of what its type names (`endUses`). Where nothing keeps such a variable, it dies as the unnamed value
would. The arguments of a `print` with more than one, none a list literal, always get such variables: they die once
the line is written, in the order of all that dies there, `var` parameters first and then the
last made first.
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
that `operandTemps` gives, from its signature (`refCallee`). A subscript
that Mojo reads late is named after the arguments after it, since its
getter is called once they are evaluated (`wrapLateGetters`); a call
whose signature has no origin names none (`wrapLateGetters_nil`). Inside a
place, the walk visits the call supplying the location, if any, then
the indices in evaluation order. A call at the root of a place that
returns a value, or a copy, a list literal or a list made of another value there, is held in a temporary of its own,
made when the call runs, of the type `valueRootTy` gives: `mk(1).n` is
the field `n` of that temporary. So is `h(1).n`, where `h` is a function value. A search of a list is no such call, since
its result is fresh storage of its own. When operations
are made explicit, `elabPlace` schedules cleanup for the point where each
index is read. The temporaries are recorded the last made first, and
declared in the order they are made.
When that type holds pointers, they point to what the call was passed.
:::

:::readable MojoGrimoire.Elab.inTemp MojoGrimoire.Elab.readField
*Rule: a field of a value in registers.* When one field is read of a temporary whose struct is `TrivialRegisterPassable`,
and the field holds no pointer, the temporary is done with, and nothing that its type names is used:
`V[origin_of(a)](raw=1).n` does not keep `a` alive. Of any other struct the value still has to end, which is a use of `a`.
:::

:::readable MojoGrimoire.Elab.orderShown MojoGrimoire.Elab.shownLast MojoGrimoire.Elab.countedShownLast MojoGrimoire.Elab.keepShownOrder MojoGrimoire.Elab.shownLast_eq_keepShownOrder
*The lists of literals are made last.* In `f([S(1)], mk())`, whose
parameters are views, the elements of the literal are evaluated before the
call of `mk`, but the list that holds them is made once every argument is
evaluated. So it is the last value made, and it is declared last. Several
such lists are made in the order of the parameters. The other hidden
variables keep their relative order. If no argument shows a literal,
the call leaves the entire order unchanged, including the hidden
variables of calls inside its arguments.
:::

:::readable MojoGrimoire.Elab.tempDecls MojoGrimoire.Elab.withTemps MojoGrimoire.Elab.tempStmt MojoGrimoire.Elab.tempBlock
*Definition: naming the temporaries of a body.* Each statement is preceded,
in its own block, by the declarations with no value of the hidden variables
of the temporaries in its expressions, in the order they are made. That
includes the condition of an `if` or a `while`. The blocks a statement holds
name their own temporaries. Numbers run on through the body, so that each
hidden variable is declared once. Each declaration kills its slot for
liveness. On each iteration of a loop the body declares its temporaries
again, so that none of them lives across the back edge. With `keep`, the
temporaries that may stay have hidden variables too, in each statement that
such a call is in or follows in its block.
:::

```pins
MojoGrimoire.Elab.endsHere 17492054585520969599

MojoGrimoire.Elab.keepsStmt 9633016875759326971

MojoGrimoire.Elab.keepsBlock 14603908353092787784

MojoGrimoire.Elab.showsEnd 11177599989214035881

MojoGrimoire.Elab.keptTy 14480221612919325260

MojoGrimoire.Elab.operandTemps 9365564272555907899

MojoGrimoire.Elab.tempUnused 13983183656197938318

MojoGrimoire.Elab.valueRootTy 4869138560894217009

MojoGrimoire.Elab.isTempArg 452870463063557742

MojoGrimoire.Elab.tempParams 4700441165644082645

MojoGrimoire.Elab.Temps 1413253150785387039

MojoGrimoire.Elab.wrapTemp 11784863823954413892

MojoGrimoire.Elab.intElemPlace 10330907777839933515

MojoGrimoire.Elab.tempPlace 15479734304850025927

MojoGrimoire.Elab.tempExpr 11664484124710298102

MojoGrimoire.Elab.tempArgs 7230409961423136137

MojoGrimoire.Elab.tempDecls 8931579115374811654

MojoGrimoire.Elab.withTemps 15160033427945691899

MojoGrimoire.Elab.tempStmt 4799612492307726837

MojoGrimoire.Elab.tempBlock 14666870581262641400

MojoGrimoire.Elab.wrapLateGetters 11397184581297453235

MojoGrimoire.Elab.wrapLateGetters_nil 4288810768146308062

MojoGrimoire.Check.computedElement 5651054008451001870

MojoGrimoire.Elab.shownLast 17163103474901197780

MojoGrimoire.Elab.givenTy 7836069657024674891

MojoGrimoire.Elab.printTemps 7084049215999331688

MojoGrimoire.Elab.orderShown 77265918305541651

MojoGrimoire.Elab.countedShownLast 12301164158679997018

MojoGrimoire.Elab.keepShownOrder 12174710476439563771

MojoGrimoire.Elab.shownLast_eq_keepShownOrder 13219689574012982184

MojoGrimoire.Elab.inTemp 13449405287005587154

MojoGrimoire.Elab.readField 9128164873010854208
```
