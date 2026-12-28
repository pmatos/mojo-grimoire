import VersoManual
import MojoGrimoire.Check.Instantiate
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.Instantiate` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Instantiation: readable blocks" =>

:::moduleDocs
:::

The instantiation phase, and the checking of whole programs in Mojo's three tiers.

Instantiation starts at `main` once the type and flow phases have
checked every body. It follows calls, including the calls that destroy
values. Only bodies reached this way are instantiated, each once.
The order from `main` is Mojo's at `-O3`, the default. Where its order
at `-O0` differs, the order is left undefined. The order at `-O3`
applies in a body and in the arguments of `range`, where a constant
index into an array is reported
before a literal of `Int`s of the wrong length whichever of the two is
written first (`MojoGrimoire.Check.Fit`).

:::readable MojoGrimoire.Check.InstExits MojoGrimoire.Check.instCond MojoGrimoire.Check.instBlock MojoGrimoire.Check.instStmt MojoGrimoire.Check.instBody
*Reachability within a body.* The parameter states on entry are those of
`bodyStates`, so a fieldless initializer already holds its receiver.
Each block contributes its reachable
statements. It also says whether control can continue past them and
whether a `break` can leave the enclosing loop. A `return`, a `break` and
a `continue` each cut off the rest of the block, and so does the failure of a
case, after which the cases behind it are reachable. When the result of a
test follows from literals (`canTake`), only the selected branch of an `if` is
reachable. The `__exit__` for errors of a `with` is reachable only when an
error of the body reaches it. Otherwise either branch can continue or break. A loop
with a constant false test skips its body. A loop with a constant true
test continues past the loop only through a reachable `break` of its own.
The test itself remains whole, but for an operand of `and` or `or` that a
literal on its left rules out: nothing in that is instantiated, at any place in an
expression.
So are the targets that the pointers among the parameters leave open
(`openStates`).
:::

:::readable MojoGrimoire.Check.stmtDrops MojoGrimoire.Check.keptDrops MojoGrimoire.Check.withDropStmt MojoGrimoire.Check.instReturnDrops MojoGrimoire.Check.synthesizedDestructors
*Where named values are destroyed.* Instantiation includes the strict
and conditional drops of named values at their last use. The drops of
an expression's operands belong to the same statement, even at a
`return`. Returning also destroys the owned values the function still
holds, such as a local whose field supplies the result. A value moved
out as the result has left the function. In a condition the operands'
drops come before control enters a branch.
A hidden temporary or the element replaced by an assignment has no
separate drop statement here. A struct that declares no `__deinit__`
has a destructor that destroys its fields, the last first.
A function that a statement only names, `f` or `_ = f`, is not instantiated,
but one that a variable takes is.
:::

:::readable MojoGrimoire.Check.instTemporary MojoGrimoire.Check.instConversion MojoGrimoire.Check.instBorrowed MojoGrimoire.Check.instExprTemps MojoGrimoire.Check.instArgTemps MojoGrimoire.Check.instPlaceTemps MojoGrimoire.Check.instStmtTemps
*Where unnamed values are destroyed.* Discarding a value instantiates
its destructor. For example, `_ = D(1)` destroys the newly constructed
value. Locating a place or a reference result creates no such value.
A call destroys the temporaries that it borrows, the last made first,
including those in a nested argument or a subscript. A parameter
passed by ownership leaves destruction to the called body.

The same rules apply to a call through a function value. Evaluating
the callee can itself borrow temporaries. Discarding the result or
lending it to another call destroys it according to the result type
of the function value. When a function name converts to a type that
takes an argument by ownership where the function only reads it,
the conversion supplies the destruction of that argument after the
call. The last such argument is destroyed first.

A search compares elements for equality and then destroys its borrowed
temporary, if any. The last-call-first rule below visits this
destruction before the element comparison.
:::

:::readable MojoGrimoire.Check.instantiate MojoGrimoire.Check.checkInstBodies MojoGrimoire.Check.checkInst MojoGrimoire.Check.checkTiers MojoGrimoire.Check.checkProgramAs MojoGrimoire.Check.checkProgram
*Rule: instantiation.* A body is instantiated once. Its own errors come
first, in the order of the body: a literal of $`\mathsf{Int}`s of the
wrong length, and a constant index out of an array's or an
$`\mathsf{Int}`'s range. Then its calls, the last first, each instantiated
depth first. A negative constant index of a list fails as a call does.
After `main` each exported function is instantiated, in the order of the
declarations (`exports`). Then no function that is always inlined may call
itself (`checkInlining`).
Only calls in reachable statements count. This includes derived equality,
which requires every field to conform to `Equatable` when its body is
instantiated. An explicit equality method bypasses field derivation.
The first error rejects the program. Type errors come before flow
errors, which come before instantiation errors. A struct that misses a
requirement of a trait it conforms to (`checkTraitRequirements`) is
rejected after the type errors of every body and before any flow
error. With the flow errors of a body comes a value that it would destroy
though only a call may (`BodyEnds.abandonedAt`). Then come
the places that a list literal moves and its call still needs (`withLiteralMoves`). The last flow check reads the bodies with their points of
destruction explicit: a part that dies on its own on one path while
another assigns whole the field of a variable that holds it is
`partiallyDestroyed` (`checkSplitParts`). In a program of several files,
flow errors are looked for only in the bodies that the main file reaches
(`flowPart`).

A temporary origin argument in a place's index is named and dies when
the index is read.
What the calls of C functions pass is compared last (`checkForeign`). When two calls disagree, one
of them may never run: they are compared once more in the bodies with the tests that their
variables make known (`settledTests`).
:::

:::readable MojoGrimoire.Check.quickCheckTiers MojoGrimoire.Check.checkTiers_eq_quick
*Theorem: the type and the flow errors use the same answers.* What the callees
of a program of one file resolve to is found once for both kinds of errors: it
gives the same first error as finding it for each. In a program of several
files, flow errors are looked for in the program cut to the bodies that the main
file reaches (`flowPart`), which has answers of its own.
:::

:::readable MojoGrimoire.Check.checkedElaboration MojoGrimoire.Check.checkedElaboration_eq
Acceptance gives the same explicit program used for instantiation. Ownership becomes explicit once, when instantiation first needs it. A type or ownership error in the first pass retains its original location and stops validation before that point.
:::

```pins
MojoGrimoire.Check.stmtDrops 8098375499638887040

MojoGrimoire.Check.keptDrops 2120073856334405599

MojoGrimoire.Check.withDropStmt 2739427303733936703

MojoGrimoire.Check.InstExits 9510275328540663986

MojoGrimoire.Check.instCond 2836569765684550066

MojoGrimoire.Check.instBlock 7199110306763230023

MojoGrimoire.Check.instStmt 10391190763485389784

MojoGrimoire.Check.instBody 7539725269249179753

MojoGrimoire.Check.instReturnDrops 11357475521225222628

MojoGrimoire.Check.instTemporary 4894044266756937562

MojoGrimoire.Check.instBorrowed 16741735388862614485

MojoGrimoire.Check.instExprTemps 14064370945956568071

MojoGrimoire.Check.instArgTemps 2377073295192140632

MojoGrimoire.Check.instPlaceTemps 11041083754047100470

MojoGrimoire.Check.instStmtTemps 8852060856737418769

MojoGrimoire.Check.synthesizedDestructors 11406849214701187321

MojoGrimoire.Check.instantiate 3601190591031165905

MojoGrimoire.Check.checkInstBodies 9497110816021269276

MojoGrimoire.Check.checkInst 958236323809724191

MojoGrimoire.Check.checkTiers 9032030275073218854

MojoGrimoire.Check.quickCheckTiers 3349119002232828798

MojoGrimoire.Check.checkTiers_eq_quick 12766818606225616238

MojoGrimoire.Check.checkProgramAs 5061641647715994266

MojoGrimoire.Check.checkProgram 5036359021378506730

MojoGrimoire.Check.checkedElaboration 9412906138241079015

MojoGrimoire.Check.checkedElaboration_eq 18354378147460950666

MojoGrimoire.Check.instConversion 12071888790840635210
```
