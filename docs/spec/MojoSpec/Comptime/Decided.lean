import VersoManual
import MojoGrimoire.Comptime.Decided
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Conditions that are known when a declaration is checked: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.numberCall MojoGrimoire.Comptime.numberCondition MojoGrimoire.Comptime.numberStmt MojoGrimoire.Comptime.numberBlock MojoGrimoire.Comptime.numbered MojoGrimoire.Comptime.numberOf
*Definition: conditions.* Each condition of an `if`, a `while` or a
`comptime if` is one condition in all the instances of the declaration that it
stands in.
:::

:::readable MojoGrimoire.Comptime.decide_ MojoGrimoire.Comptime.decided?
*Rule: conditions known in every instance.* A condition is known when its
normal form is, for all values of the parameters. One that is true of an
instance alone is not known, so `if n > 0` in `f[3]` is a test like any other
for what each path does with the variables.
:::

:::readable MojoGrimoire.Comptime.Stmt.breaks MojoGrimoire.Comptime.Stmt.blockBreaks MojoGrimoire.Comptime.ends MojoGrimoire.Comptime.Stmt.readsFirst MojoGrimoire.Comptime.Stmt.blockReadsFirst
*Definition: what a branch reads.* A branch reads a variable when some path
through it uses the value that the variable has before the branch. A path ends
at a `return`, a `raise`, a `break` or a `continue`.
:::

```pins

MojoGrimoire.Comptime.numberCall 17624105654527491787

MojoGrimoire.Comptime.numberCondition 14333944975697473717

MojoGrimoire.Comptime.numberStmt 11598161541978945316

MojoGrimoire.Comptime.numberBlock 7425843181193444714

MojoGrimoire.Comptime.numbered 13120830768576698886

MojoGrimoire.Comptime.numberOf 15337222439964970910

MojoGrimoire.Comptime.decide_ 15072930485875890363

MojoGrimoire.Comptime.decided? 13000536208980074599

MojoGrimoire.Comptime.Stmt.breaks 3518129148633817131

MojoGrimoire.Comptime.Stmt.blockBreaks 10807780927452270051

MojoGrimoire.Comptime.ends 4832195671158915690

MojoGrimoire.Comptime.Stmt.readsFirst 3237342358628390987

MojoGrimoire.Comptime.Stmt.blockReadsFirst 2720479503396914281
```
