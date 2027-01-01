import VersoManual
import MojoGrimoire.Check.Abandoned
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Abandoned`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Values that a call must destroy: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Check.anyExplicit MojoGrimoire.Check.explicitPlace MojoGrimoire.Check.explicitValue MojoGrimoire.Check.madeTy MojoGrimoire.Check.temporaryName
*Definition: values that a call must destroy.* A value whose type lacks
`Deinitable` (`lacksBound`) is never destroyed by Mojo. It ends when it moves
into a call that takes it, a method with `deinit self` for example, or it moves
to a new owner, which has the same duty. An expression makes such a value when
it is no place and no call that returns a reference. A value that no variable
holds is named `(expression temporary)`.
:::

:::readable MojoGrimoire.Check.edgeEnv MojoGrimoire.Check.edgeEnv_eq MojoGrimoire.Check.leadsUnread MojoGrimoire.Check.endsUnread MojoGrimoire.Check.spareDrops MojoGrimoire.Check.wayOut MojoGrimoire.Check.openEdges MojoGrimoire.Check.openBlock MojoGrimoire.Check.edgedProgram
*Definition: the ways out of a body.* A declaration makes its name and type visible to the rest of the block.
Each statement that may raise has a way
out of its own, on which every value that a variable still holds dies. The value
that the statement stores is not there on that way, and what its operands have
taken is gone. In a `try` that way leads to the handler, and otherwise out of the
function, where the `out` parameter dies too. Code that is not read, such as the
branch that a `comptime if` drops or what follows `comptime assert False`, destroys nothing.
:::

:::readable MojoGrimoire.Check.takesOver MojoGrimoire.Check.heldAcrossRaise MojoGrimoire.Check.untypedNone MojoGrimoire.Check.borrowsExplicit MojoGrimoire.Check.abandonedIn MojoGrimoire.Check.abandonedArgs MojoGrimoire.Check.abandonedAt MojoGrimoire.Check.leavesStmt MojoGrimoire.Check.leavesBlock MojoGrimoire.Check.abandonedRest MojoGrimoire.Check.abandonedStmt MojoGrimoire.Check.abandonedBlock
*Rule: values that no variable holds.* A new value needs an owner. It has one
when a variable or a field is initialized with it, when it is returned, when it is
an element of a literal, and when it is the argument of a `var` or `deinit`
parameter or the receiver of a method that takes `self` so. A value that a call
only borrows, that `print`, `len`, an operator or a condition reads, or that a
statement leaves unused dies there, which is `missingExplicitDestruction`. So does one that `deinit_with`
gives to a function that only borrows it. An
argument that is made before a later one that may raise dies on the way out of
that one, which is the same error. So does a variable of which the function
returns a part, such as `return t[1]`. A `None` whose type nothing says, as in
`f(None)` for a parameter of the type `Optional[T]`, holds no value to lose.
Statements that no path reaches do not count.
:::

:::readable MojoGrimoire.Check.receivesWhole MojoGrimoire.Check.givesAway MojoGrimoire.Check.anyGivesAway MojoGrimoire.Check.splitsWhole MojoGrimoire.Check.anySplitsWhole
*Rule: a `deinit` parameter that one branch gives away.* A `deinit` parameter
ends field by field, so its type need not be `Deinitable`. When one branch of an
`if` moves it whole and the other does not, and both go on, it dies whole at the
end of the other, which is `missingExplicitDestruction`:

```
def finish(deinit self):
    if self.n > 0:
        self^.close()
```
:::

:::readable MojoGrimoire.Check.abandonedValue
*Rule: a body destroys nothing that only a call may.* A body is rejected,
`missingExplicitDestruction`, when a value whose type lacks `Deinitable` would
die in it on any path, those of the errors included: at its last use, at the end
of its scope, where two branches join of which one has moved it, where an
assignment replaces it, or as a value that no variable holds. A program that is
not rejected runs as the rules of destruction say.
:::

:::readable MojoGrimoire.Check.takenBodies MojoGrimoire.Check.uncheckedEnds MojoGrimoire.Check.BodyEnds MojoGrimoire.Check.bodyEnds MojoGrimoire.Check.BodyEnds.abandonedAt
*Rule: bodies that are not looked at again.* The body of a default method is
looked at in its trait, where `self` has only what the trait gives, and not once
more in each struct that takes it. The methods of the library's types end every
such value, or cannot be called with one. A requirement of a trait has no body,
so nothing dies in it, and neither has the signature that an import looks at. Every other body is looked at with the structs that the
declarations before it resolve.
:::

```pins
MojoGrimoire.Check.anyExplicit 12991839402742030606

MojoGrimoire.Check.explicitPlace 8314613908444116164

MojoGrimoire.Check.explicitValue 5844973011807186799

MojoGrimoire.Check.madeTy 16621296926026889715

MojoGrimoire.Check.temporaryName 7271024944894579808

MojoGrimoire.Check.spareDrops 11090583595640634138

MojoGrimoire.Check.wayOut 17710694473768543461

MojoGrimoire.Check.openEdges 12162221429012734495

MojoGrimoire.Check.openBlock 8912755483043531967

MojoGrimoire.Check.edgedProgram 7275549762850554917

MojoGrimoire.Check.takesOver 8832094874929030463

MojoGrimoire.Check.heldAcrossRaise 17145702128927517714

MojoGrimoire.Check.abandonedIn 223923571035154954

MojoGrimoire.Check.abandonedArgs 15518973236743670161

MojoGrimoire.Check.abandonedAt 1353121588042338536

MojoGrimoire.Check.leavesStmt 6463344400624886049

MojoGrimoire.Check.leavesBlock 6211713808439328089

MojoGrimoire.Check.abandonedStmt 7782143574428407220

MojoGrimoire.Check.abandonedBlock 11865927431139199559

MojoGrimoire.Check.receivesWhole 10890297987192383075

MojoGrimoire.Check.givesAway 3816405284452541127

MojoGrimoire.Check.anyGivesAway 607891917977525843

MojoGrimoire.Check.splitsWhole 5731484183555137346

MojoGrimoire.Check.anySplitsWhole 3337811824020640402

MojoGrimoire.Check.abandonedValue 3707790634536506118

MojoGrimoire.Check.BodyEnds 12036279023418368071

MojoGrimoire.Check.bodyEnds 17538942824016252942

MojoGrimoire.Check.BodyEnds.abandonedAt 1859514457704106066

MojoGrimoire.Check.takenBodies 7642019653128195529

MojoGrimoire.Check.uncheckedEnds 9928131282021959407

MojoGrimoire.Check.endsUnread 17121586900957131649

MojoGrimoire.Check.untypedNone 15096688299087063704

MojoGrimoire.Check.abandonedRest 8165525576599620484

MojoGrimoire.Check.leadsUnread 13205553583202002242

MojoGrimoire.Check.borrowsExplicit 17886491990337264756

MojoGrimoire.Check.edgeEnv 8774868047877532779

MojoGrimoire.Check.edgeEnv_eq 1491479548817355156
```
