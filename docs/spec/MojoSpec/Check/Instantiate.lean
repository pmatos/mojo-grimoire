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
a `continue` each cut off the rest of the block. When the result of a
test follows from literals, only the selected branch of an `if` is
reachable. Otherwise either branch can continue or break. A loop
with a constant false test skips its body. A loop with a constant true
test continues past the loop only through a reachable `break` of its own.
The test itself remains whole, including both operands of `and` and `or`.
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

:::readable MojoGrimoire.Check.instantiate MojoGrimoire.Check.checkInstBodies MojoGrimoire.Check.checkInst MojoGrimoire.Check.checkSplitParts MojoGrimoire.Check.checkTiers MojoGrimoire.Check.checkProgramAs MojoGrimoire.Check.checkWithBodies MojoGrimoire.Check.checkProgram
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
error. The last flow check reads the bodies with their points of
destruction explicit: a part that dies on its own on one path while
another assigns whole the field of a variable that holds it is
`partiallyDestroyed` (`checkSplitParts`). In a program of several files,
flow errors are looked for only in the bodies that the main file reaches
(`flowPart`).

A temporary origin argument in a place's index is named and dies when
the index is read. A program that the tiers accept and that holds a
constant test that makes code dead (`programFolds`) is rejected at
its first test of an $`\mathsf{Int}` or a list, as `typeMismatch`
(`checkFolded`).
:::

:::readable MojoGrimoire.Check.sourceBodies MojoGrimoire.Check.checkFolded
*Tests in a program that folds.* The bodies written in the source
are checked again in the type phase, with the test of an
$`\mathsf{Int}` or a list rejected (`State.folds`). Free functions come
in declaration order, followed by the members of the structs. The
first such test rejects the program where it occurs. This pass runs
only after the three tiers succeed, so an error in any tier takes
precedence.
:::

:::readable MojoGrimoire.Check.checkedElaboration MojoGrimoire.Check.checkedElaboration_eq
Acceptance gives the same explicit program used for instantiation. Ownership becomes explicit once, when instantiation first needs it. A type or ownership error in the first pass retains its original location and stops validation before that point.
:::

```pins
MojoGrimoire.Check.stmtDrops 12323041074265458108

MojoGrimoire.Check.keptDrops 11857560971814078660

MojoGrimoire.Check.withDropStmt 13837916016911508050

MojoGrimoire.Check.InstExits 9510275328540663986

MojoGrimoire.Check.instCond 7988724150259226191

MojoGrimoire.Check.instBlock 14110905710407031663

MojoGrimoire.Check.instStmt 9808689669827064743

MojoGrimoire.Check.instBody 545104853343151439

MojoGrimoire.Check.instReturnDrops 14744008215413898597

MojoGrimoire.Check.instTemporary 16549901509428421507

MojoGrimoire.Check.instBorrowed 17287802326384926188

MojoGrimoire.Check.instExprTemps 18354146499765177588

MojoGrimoire.Check.instArgTemps 3891288388878876306

MojoGrimoire.Check.instPlaceTemps 15201516957077955877

MojoGrimoire.Check.instStmtTemps 3946878016992228263

MojoGrimoire.Check.synthesizedDestructors 17211254959922013331

MojoGrimoire.Check.instantiate 187131584886369015

MojoGrimoire.Check.checkInstBodies 3069599041823955073

MojoGrimoire.Check.checkInst 16674635119175891693

MojoGrimoire.Check.checkTiers 15735029693746623014

MojoGrimoire.Check.checkProgramAs 7978008614184111697

MojoGrimoire.Check.checkWithBodies 8996443094858859960

MojoGrimoire.Check.checkProgram 6497014305638464191

MojoGrimoire.Check.sourceBodies 12898095536917594853

MojoGrimoire.Check.checkFolded 4653971306729170441

MojoGrimoire.Check.checkedElaboration 11912764759510715729

MojoGrimoire.Check.checkedElaboration_eq 18354378147460950666

MojoGrimoire.Check.instConversion 4867352853113861853

MojoGrimoire.Check.checkSplitParts 14106560088251269071
```
