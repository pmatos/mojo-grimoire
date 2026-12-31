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
\mathit{assignment} & ::= & (\mathit{target}~{=} \mid \mathit{target}~\mathit{op}{=})^*~e \mid \mathit{target} \\
\mathit{target} & ::= & \mathsf{var}~\mathit{pattern}~(:\mathit{type})^? \mid \mathsf{ref}~\mathit{pattern} \mid \mathsf{ref}~x : \mathit{type} \mid e~(:\mathit{type})^?
\end{array}`

:::readable MojoGrimoire.Parse.Target MojoGrimoire.Parse.ChainLink MojoGrimoire.Parse.target MojoGrimoire.Parse.declaredView MojoGrimoire.Parse.namesTarget
*Definition: targets.* A target says where an `=` stores: into the names that
`var` declares, into those that `ref` binds, or into the place that an
expression names. The parts of a tuple are targets too. A type may follow a
target, but for a `ref` of several names, and an operator may stand before the `=`.
The type of a view may name its origin, as in `Span[T, origin_of(xs[0])]`, or leave it to
the value, as in `Span[T, _]`.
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
is a new value there, which cannot change: `immutablePlace`. A list that is written out lies in no place, so after
`ref x = [a, b]` the name $`x` holds it as a variable does.
:::

:::readable MojoGrimoire.Parse.chainStmts MojoGrimoire.Parse.ChainLink.takesElements MojoGrimoire.Parse.linkValue MojoGrimoire.Parse.hasElement MojoGrimoire.Parse.ChainLink.hasElement MojoGrimoire.Parse.keepsIndex MojoGrimoire.Parse.hoistIndices MojoGrimoire.Parse.chainIndices
*Rule: chains.* `a = b = e` is read from the right. It stores $`e` into $`b`,
and then the value of $`b` into $`a`, as the statements `b = e` and `a = b`
do. So `var a = b = 3` declares $`a` alone, and a value that cannot be copied
cannot pass through a chain when $`b` is used later. `a = b += e` stores
$`\mathsf{None}` into $`a`. A `ref` binds only a name that is itself bound by
a `ref`.

The value of an element is that element, or $`\mathsf{None}` when a setter stores it, as a
dictionary does. The value of `_` is $`e` itself, moved and not copied, once
it is converted to the type after `_:`. A tuple of targets has a value that nothing may use:
`uninitializedUse`.

The indices in the targets are evaluated first, those of the first target before those of the
second, and $`e` after them all. A target that a getter gives is found right after its own
indices, as the section on the places in a chain says.

The value of a list pattern is what it took apart, so in `a = [b, c] = e` the variable
$`a` takes the whole sequence.
:::

:::readable MojoGrimoire.Parse.lastTarget MojoGrimoire.Parse.targetRoot MojoGrimoire.Parse.assignment MojoGrimoire.Parse.ChainLink.placed MojoGrimoire.Parse.firstName
*Rule: a target with no value.* `var x: T` declares a variable that has no
value yet. When $`T` is a view it must name its origin: nothing else gives one, so
`var x: Span[T, _]` alone is `invalidType`. `var (a, b)` with no value gives its names no type,
an `invalidType` too. A type after a place, `x: T`, stores nothing: $`T` must be a type,
and $`x` must be a place that the program may assign to. An element there is evaluated. An
expression with neither a type nor an `=` is evaluated, and its value is discarded.

A call may stand before an `=` too, as in `u.value() = e`. The value is then
stored where the reference that the call returns points. A `lambda` may stand there as a literal may,
and nothing can be stored into either: `immutablePlace`, after the errors of $`e` when the target has no operator.
:::

:::readable MojoGrimoire.Parse.bindsSelf
*Rule: `Self`.* No target, parameter or declaration has the name `Self`.
:::

:::readable MojoGrimoire.Parse.unboundStmts MojoGrimoire.Parse.writtenTypes MojoGrimoire.Parse.partValues
*Rule: a pattern with no value.* `var (a, b): Tuple[X, Y]` declares $`a` with the
type $`X` and $`b` with the type $`Y`. A type that is no tuple is a
`typeMismatch`, and with no type the names have none, as in `var x, y`, `ref x` and
`var x += 1`: `invalidType`. The names of a
pattern in brackets are not declared: `var [a, b]` reads them, and `var [a]: T`
does nothing but evaluate $`T`. After `var` or `ref`, a place such as `p.x` may
stand with a type too, and is read. `ref a: T` with no value declares a
name that refers to nothing yet, so that a use of it is `uninitializedUse`.
A tuple type that has a name of its own is outside the subset there.
:::

```pins
MojoGrimoire.Parse.Target 8255505661173795046

MojoGrimoire.Parse.ChainLink 10933636610235687210

MojoGrimoire.Parse.target 6526987947325604121

MojoGrimoire.Parse.namesTarget 8809926285588789682

MojoGrimoire.Parse.storeInto 18048881634787820984

MojoGrimoire.Parse.typeOnly 2393457933680640854

MojoGrimoire.Parse.typedName 1636993919966820155

MojoGrimoire.Parse.takesContext 564433007769885507

MojoGrimoire.Parse.chainStmts 1950954892518044990

MojoGrimoire.Parse.linkValue 1703206330662257245

MojoGrimoire.Parse.lastTarget 17709750644658594862

MojoGrimoire.Parse.targetRoot 8525670451697985976

MojoGrimoire.Parse.assignment 16371887877745057685

MojoGrimoire.Parse.ChainLink.placed 2104640043381670861

MojoGrimoire.Parse.hasElement 7317675265604868091

MojoGrimoire.Parse.keepsIndex 7416968663200962949

MojoGrimoire.Parse.hoistIndices 10962513347385814172

MojoGrimoire.Parse.chainIndices 7803477445726536739

MojoGrimoire.Parse.firstName 534935182253559796

MojoGrimoire.Parse.bindsSelf 18038307493695281373

MojoGrimoire.Parse.ChainLink.takesElements 6355822090783989702

MojoGrimoire.Parse.declaredView 7306547752799964353

MojoGrimoire.Parse.unboundStmts 1473386199852920374

MojoGrimoire.Parse.writtenTypes 8767899652477064044

MojoGrimoire.Parse.partValues 16110374557513115959

MojoGrimoire.Parse.ChainLink.hasElement 1615212210924585701
```
