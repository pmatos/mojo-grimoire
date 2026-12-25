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
stands in. The patterns of compile-time code have become such conditions before.
:::

:::readable MojoGrimoire.Comptime.mayMatchType MojoGrimoire.Comptime.typeCondition MojoGrimoire.Comptime.typeChain MojoGrimoire.Comptime.mayBeType
*Rule: a `match` on a type.* A `match` whose subject is a type is decided when the
program is built, as a chain of `comptime if`, and each case asks whether the type
is another one:

```
def name[T: AnyType]() -> String:
    match T:
        case == Int: return "Int"
        case _: return "another"
```

The `if` clause of a case is a condition of the running program there. The cases
that are not chosen are checked.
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
MojoGrimoire.Comptime.numberCall 687307081912778877

MojoGrimoire.Comptime.numberCondition 10022352584991037170

MojoGrimoire.Comptime.numberStmt 15168344557800151308

MojoGrimoire.Comptime.numberBlock 7433855911310834657

MojoGrimoire.Comptime.numbered 13244513883888577073

MojoGrimoire.Comptime.numberOf 15901108997155299207

MojoGrimoire.Comptime.decide_ 17818892299114566259

MojoGrimoire.Comptime.decided? 5137190064085022456

MojoGrimoire.Comptime.Stmt.breaks 1552219251954337812

MojoGrimoire.Comptime.Stmt.blockBreaks 11491601670878797153

MojoGrimoire.Comptime.ends 17799868920208187737

MojoGrimoire.Comptime.Stmt.readsFirst 6421726017305559172

MojoGrimoire.Comptime.Stmt.blockReadsFirst 8102850481806423070

MojoGrimoire.Comptime.mayMatchType 12323349356761608239

MojoGrimoire.Comptime.typeCondition 10979636549982236447

MojoGrimoire.Comptime.typeChain 12375310960300482489

MojoGrimoire.Comptime.mayBeType 5400389265009234596
```
