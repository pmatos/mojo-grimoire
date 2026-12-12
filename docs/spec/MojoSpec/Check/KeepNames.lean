import VersoManual
import MojoGrimoire.Check.KeepNames
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements and scopes keep a variable" =>

:::moduleDocs
:::

A statement settles a variable `x` if it keeps the record of `x` and only
adds variables before the others, none named `x`. A scope keeps the record
of `x` and the names of all the variables if its block settles `x`, since
the scope removes the variables it adds. A conditional and a loop settle
`x` if their scopes keep it.

:::readable MojoGrimoire.Check.Untouched.Settles MojoGrimoire.Check.Untouched.ScopeKeeps MojoGrimoire.Check.Untouched.ScopeKeeps.keeps MojoGrimoire.Check.Untouched.Steady.settles MojoGrimoire.Check.Untouched.settles_cons
A step settles `x` when it keeps the record of `x` and adds only
variables not named `x` before the others; a scope keeps `x` when it
keeps its record and the names of all the variables. A step that keeps
`x` steady settles it, and a block of statements that each settle `x`
settles it.
:::

:::readable MojoGrimoire.Check.Untouched.drop_new MojoGrimoire.Check.Untouched.endScope_vars MojoGrimoire.Check.Untouched.checkScope_keeps
Dropping the records of the new names keeps the others and the record of
a name that is not new. The end of a scope keeps the variables it had at
its start. So a scope whose block settles `x` keeps it.
:::

:::readable MojoGrimoire.Check.Untouched.zipWith_names MojoGrimoire.Check.Untouched.joinStates_names MojoGrimoire.Check.Untouched.checkCond_vars MojoGrimoire.Check.Untouched.checkIf_settles MojoGrimoire.Check.Untouched.checkWhile_settles
Merging lists of records aligned by name keeps the names, and so does a
join. The condition of a plain test preserves every record and reachability. An `if` and a
`while` loop of a plain test whose scopes keep `x` settle it, when the
loop's body holds no $`\mathsf{break}` or $`\mathsf{continue}` of its
own.
:::

```pins
MojoGrimoire.Check.Untouched.Settles 4525090983529327827

MojoGrimoire.Check.Untouched.ScopeKeeps 17576313876316090252

MojoGrimoire.Check.Untouched.ScopeKeeps.keeps 2824466986489232181

MojoGrimoire.Check.Untouched.Steady.settles 3460822008101458283

MojoGrimoire.Check.Untouched.settles_cons 17217476898626735898

MojoGrimoire.Check.Untouched.drop_new 4829311257645656428

MojoGrimoire.Check.Untouched.endScope_vars 12721938620874983085

MojoGrimoire.Check.Untouched.checkScope_keeps 14590164190185244284

MojoGrimoire.Check.Untouched.zipWith_names 16932442046349399982

MojoGrimoire.Check.Untouched.joinStates_names 10503979511615747739

MojoGrimoire.Check.Untouched.checkCond_vars 9252844902555153235

MojoGrimoire.Check.Untouched.checkIf_settles 17576038595448817996

MojoGrimoire.Check.Untouched.checkWhile_settles 4355047552629298814
```
