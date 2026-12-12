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

Mojo instantiates the functions from `main`, after its pass
manager has checked every body, and reports the first that fails: a
literal of `Int`s of the wrong length, or a constant index out of an
array's or an `Int`'s range, in a body, in the order of the body, and
then each of its calls, the last first, depth first. A negative constant
index of a list fails as a call does, and the destructor of a value is
called where the value is destroyed, the one that the struct declares or
else the one that Mojo synthesizes for its fields, and a list's
or an array's calls its elements': the `drop` statements of the body
with its destruction explicit show where (`MojoGrimoire.Elab.elabProgram`),
kept among the body's own statements, with a value that an
expression destroys destroyed after its statement (`withDropStmts`). A body is instantiated once. The
bodies that `main` does not reach are then checked in the order of the
declarations, which Appendix A lists as a divergence. The order from
`main` is Mojo's at `-O3`, the default. Where its order at `-O0` differs,
the order is left undefined: `-O3`'s is kept in a body and in the
arguments of `range`, where a constant index into an array is reported
before a literal of `Int`s of the wrong length whichever of the two is
written first (`MojoGrimoire.Check.Fit`).

:::readable MojoGrimoire.Check.stmtDrops MojoGrimoire.Check.keptDrops MojoGrimoire.Check.withDropStmt MojoGrimoire.Check.withDropStmts MojoGrimoire.Check.instantiationView MojoGrimoire.Check.dropsProgram MojoGrimoire.Check.synthesizedDestructors
*Definition: where values are destroyed.* The instantiation phase checks
each body as written, keeping the strict and conditional drops that
the destruction of values adds after a last use. It erases the other changes of
the destruction of values. A value that an expression destroys
is destroyed by a `drop` statement after the statement, or, in a
condition, at the start of each block it leads to and after a loop. The
hidden variables of temporaries and the elements that an assigned value
replaces before it builds the new one there are erased with their
declarations and their drops (`keptDrops`), as a temporary is everywhere
else in validation. A struct that declares no
`__deinit__` has the destructor that Mojo synthesizes, which
destroys its fields, the last first.
:::

:::readable MojoGrimoire.Check.instantiate MojoGrimoire.Check.checkInstBodies MojoGrimoire.Check.checkInst MojoGrimoire.Check.checkTiers MojoGrimoire.Check.checkProgramAs MojoGrimoire.Check.checkWithBodies MojoGrimoire.Check.checkProgram
*Rule: instantiation.* A body is instantiated once. Its own errors come
first, in the order of the body: a literal of $`\mathsf{Int}`s of the
wrong length, and a constant index out of an array's or an
$`\mathsf{Int}`'s range. Then its calls, the last first, each instantiated
depth first; a negative constant index of a list fails as a call does.
The instantiation starts from `main`, and then takes the bodies that
`main` does not reach, in the order of the declarations. A
program is checked in the type phase, then the flow phase, then the
instantiation phase, and rejected with the first error found.

A temporary origin argument in a place's index is named and dies when
the index is read. A program that the tiers accept and that holds a
constant test that makes code dead, or an integer literal expression
that Mojo and execution compute differently
(`programFolds`), is rejected at its first test of an
$`\mathsf{Int}` or a list, as `typeMismatch` (`checkFolded`).
:::

:::readable MojoGrimoire.Check.sourceBodies MojoGrimoire.Check.checkFolded
*Rule: tests in a program that folds.* The bodies written in the source,
in the order of the type phase (the free functions in the order of their
declarations, then the members of the structs), are checked again in the type phase, with the test of an
$`\mathsf{Int}` or a list rejected (`State.folds`), and the first such
test rejects the program where it is. This pass runs once, after the
first, so a program that Mojo rejects for another error gets
that error first, and the walk of the program that finds a constant test
runs once per check of a program.
:::

:::readable MojoGrimoire.Check.checkedElaboration MojoGrimoire.Check.checkedElaboration_eq
Acceptance gives the same explicit program used for instantiation. Ownership becomes explicit once, when instantiation first needs it. A type or ownership error in the first pass retains its original location and stops validation before that point.
:::

```pins
MojoGrimoire.Check.stmtDrops 12323041074265458108

MojoGrimoire.Check.keptDrops 16195951415787045623

MojoGrimoire.Check.withDropStmt 12969755890916816222

MojoGrimoire.Check.withDropStmts 8462188809995181205

MojoGrimoire.Check.instantiationView 15111259893756881646

MojoGrimoire.Check.dropsProgram 7770467816509790225

MojoGrimoire.Check.synthesizedDestructors 13822097072218676703

MojoGrimoire.Check.instantiate 6610854553573339209

MojoGrimoire.Check.checkInstBodies 13631374591845097255

MojoGrimoire.Check.checkInst 16674635119175891693

MojoGrimoire.Check.checkTiers 16145566142158203812

MojoGrimoire.Check.checkProgramAs 7978008614184111697

MojoGrimoire.Check.checkWithBodies 8996443094858859960

MojoGrimoire.Check.checkProgram 6497014305638464191

MojoGrimoire.Check.sourceBodies 12898095536917594853

MojoGrimoire.Check.checkFolded 14161168007573087119

MojoGrimoire.Check.checkedElaboration 11912764759510715729

MojoGrimoire.Check.checkedElaboration_eq 18354378147460950666
```
