import VersoManual
import MojoGrimoire.Parse.Assignment
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Assignment`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The syntax of assignments: readable blocks" =>

:::moduleDocs
:::

A declaration, an assignment and an expression that stands alone are read by
one rule.

$$`\begin{array}{lcl}
\mathit{assignment} & ::= & (\mathit{target}~{=} \mid \mathit{target}~\mathit{op}{=})^*~e \mid \mathsf{var}~x~(:\mathit{type})^? \mid e : \mathit{type} \\
\mathit{target} & ::= & \mathsf{var}~\mathit{pattern}~(:\mathit{type})^? \mid \mathsf{ref}~\mathit{pattern} \mid \mathsf{ref}~x : \mathit{type} \mid e~(:\mathit{type})^?
\end{array}`

:::readable MojoGrimoire.Parse.Target MojoGrimoire.Parse.ChainLink MojoGrimoire.Parse.target MojoGrimoire.Parse.namesTarget
*Definition: targets.* A target says where an `=` stores: into the names that
`var` declares, into those that `ref` binds, or into the place that an
expression names. The parts of a tuple are targets too. A type may follow a
target, but for a `ref` of several names, and an operator may stand before the `=`.
:::

:::readable MojoGrimoire.Parse.storeInto MojoGrimoire.Parse.typeOnly MojoGrimoire.Parse.typedName MojoGrimoire.Parse.takesContext
*Rule: storing a value.* `var x: T = e` declares $`x` with the type $`T`.
A place that exists keeps its own type. So `x: T = e` evaluates $`T`, which
must be a type, and then stores $`e` into $`x` as `x = e` does. For example,
with an `Int` $`x`, `x: String = 5` stores 5.

A literal in brackets or braces, a tuple, a conditional and a member of the type
that is expected, such as `.red`, take the type of their parts
from where they stand. Such a value after `x: T =` is a $`T` first, and it is
the $`T` that is stored. So `x: List[Int8] = [1]` is an error when $`x` is a
`List[Int]`.

`_: T = e` converts $`e` to $`T` and discards it. A tuple or a list of targets
takes apart the value. A tuple has no operator such as `+=`, and a list of targets
is a new value there, which cannot change: `immutablePlace`.
:::

:::readable MojoGrimoire.Parse.chainStmts MojoGrimoire.Parse.ChainLink.takesElements MojoGrimoire.Parse.linkValue MojoGrimoire.Parse.hasElement MojoGrimoire.Parse.fixedIndices
*Rule: chains.* `a = b = e` is read from the right. It stores $`e` into $`b`,
and then the value of $`b` into $`a`, as the statements `b = e` and `a = b`
do. So `var a = b = 3` declares $`a` alone, and a value that cannot be copied
cannot pass through a chain when $`b` is used later. `a = b += e` stores
$`\mathsf{None}` into $`a`. A `ref` binds only a name that is itself bound by
a `ref`.

The value of a list pattern is what it took apart, so in `a = [b, c] = e` the variable
$`a` takes the whole sequence.

An element, a tuple of targets or `_` that gives its value to the target before it is
outside the subset, and so is a computed index in a target before the last.
:::

:::readable MojoGrimoire.Parse.lastTarget MojoGrimoire.Parse.targetRoot MojoGrimoire.Parse.assignment MojoGrimoire.Parse.ChainLink.placed
*Rule: a target with no value.* `var x: T` declares a variable that has no
value yet. A type after a place, `x: T`, stores nothing: $`T` must be a type,
and $`x` must be a variable that the program may assign to. After an element
or a parameter it is outside the subset. An expression with neither a type nor
an `=` is evaluated, and its value is discarded.

A call may stand before an `=` too, as in `u.value() = e`. The value is then
stored where the reference that the call returns points.
:::

:::readable MojoGrimoire.Parse.unboundStmts MojoGrimoire.Parse.writtenTypes MojoGrimoire.Parse.partValues
*Rule: a pattern with no value.* `var (a, b): Tuple[X, Y]` declares $`a` with the
type $`X` and $`b` with the type $`Y`. A type that is no tuple is a
`typeMismatch`, and with no type the names have none, an `invalidType`. The names of a
pattern in brackets are not declared: `var [a, b]` reads them, and `var [a]: T`
does nothing but evaluate $`T`. After `var` or `ref`, a place such as `p.x` may
stand with a type too, and is read. `ref a: T` with no value binds nothing.
A tuple type that has a name of its own is outside the subset there.
:::

```pins

MojoGrimoire.Parse.Target 8255505661173795046

MojoGrimoire.Parse.ChainLink 10933636610235687210

MojoGrimoire.Parse.target 6526987947325604121

MojoGrimoire.Parse.namesTarget 13426658424169069604

MojoGrimoire.Parse.storeInto 13997198959073659275

MojoGrimoire.Parse.typeOnly 2393457933680640854

MojoGrimoire.Parse.typedName 1636993919966820155

MojoGrimoire.Parse.takesContext 10517453275856821426

MojoGrimoire.Parse.chainStmts 2563270788178400098

MojoGrimoire.Parse.linkValue 12336079504239212178

MojoGrimoire.Parse.fixedIndices 13720559111686836488

MojoGrimoire.Parse.lastTarget 9372419615763830643

MojoGrimoire.Parse.targetRoot 8525670451697985976

MojoGrimoire.Parse.assignment 2880925915181361037

MojoGrimoire.Parse.ChainLink.placed 6437323435704166556

MojoGrimoire.Parse.hasElement 7317675265604868091

MojoGrimoire.Parse.ChainLink.takesElements 6355822090783989702

MojoGrimoire.Parse.unboundStmts 18356423313493301722

MojoGrimoire.Parse.writtenTypes 8767899652477064044

MojoGrimoire.Parse.partValues 16110374557513115959
```
