import VersoManual
import MojoGrimoire.Parse.WriteTargets
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.WriteTargets` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Destinations of writes: readable blocks" =>

:::moduleDocs
:::

A write finds its destination before it evaluates the value. An augmented
assignment reads and writes the same destination, and finds it once.

:::readable MojoGrimoire.Parse.targetCall MojoGrimoire.Parse.bindTarget (pin := MojoGrimoire.Parse.saveDestination) (pin := MojoGrimoire.Parse.genericIndexArg)
*Rule: the destination of a write.* If a call supplies the base of a
destination, save the returned location once before the write, in the
same block. Thus `f(p).a += g()` runs `f` just once, even though the
operation both reads and writes the field. In `xs[f()] += g()`, `f` runs
once, before `g`, and the read and the write use the same index. So `f`
may change what it reads: with `c = range(2)`, `xs[next(c)] += 1` takes one
value from `c`.

A range has no setter, so its index keeps the getter's type requirements
even when a reference call occurs in the destination. For example, a singleton
list literal cannot become an integer index by saving it in an integer
variable. An error in that index precedes an error in a following lane
index. Calls in the assigned value remain in their own operands.
:::

:::readable MojoGrimoire.Parse.savesIndices MojoGrimoire.Parse.intIndices MojoGrimoire.Parse.placeRunsCall MojoGrimoire.Parse.exprRunsCall MojoGrimoire.Parse.anyRunsCall MojoGrimoire.Parse.indexStays MojoGrimoire.Parse.variableIndex MojoGrimoire.Parse.getsReference MojoGrimoire.Parse.getterCalls MojoGrimoire.Parse.getterCallsIn MojoGrimoire.Parse.indexLate
*Rule: when indices are saved.* The indices of an augmented assignment are
saved when one of them runs a call: a function, a method, an initializer,
or an operator or a subscript of a struct, which are calls too. Then the
other indices are saved with it, in order, so that a later one cannot change
an earlier one. With $`i = 0`, `xs[i][f()] += 1` uses the old value of $`i`
even if `f` changes $`i`.

Two kinds of index are never saved (`indexStays`). A constant such as `1` or
`2 - 1` keeps the check of its value before the program runs. A place that is
the index of an element of an `Int`, such as `i` in `k[i] += f()`, is an
argument of `__setitem__`, which reads it after the value (`indexLate`). So
when $`i` is a reference, the program is rejected if `f` invalidates it. If
such a place runs a call or has an index of its own that is not a constant,
only the call and the indices in the place are saved: in `k[xs[i]][f()] += 1`, `xs[i]` is read
after the value, but with the old $`i`, and in `k[ys[g()]] += f()`, `g` runs once, before `f`, and the element of
`ys` is read after `f`. An index that is itself a call that returns a
reference is read late too, through that reference. A subscript of a struct
is a call of its getter (`getsReference`): in `k[g[0]] += f()`, the getter runs
once, before `f`, and the reference that it returns is read after `f`. If the
getter returns a value, that value is saved. The same holds for a subscript
of a struct in the destination itself (`getterCalls`): in
`f(p)[0][i] += g()`, where the getter returns a reference, the getter runs
once, and the rest of the destination follows the rules above.

When no index runs a call, none is saved, since evaluating them again has no
effect of its own. Nothing is saved either when the destination has no type
or an index is not an `Int`, since the write is then rejected for that
error, but a call in the destination that returns a reference is always
saved, with the computed indices. When the destination is a struct, its
method, such as `__iadd__`, takes it once.
:::

:::readable MojoGrimoire.Parse.inElement
*Rule: elements inside elements.* In `rows[f()][g()] += 1`, the element
`rows[f()]` is bound to a reference before `g` runs, also when `g` is in an
index that is read late, as in `xs[f()][ys[g()]] += 1`. So its index is checked
against the bounds first, and `g` does not run when it is out of bounds. If
`g` may remove elements from `rows`, the reference is no longer valid and
the program is rejected. An element of an `Int` has no memory origin, so the
reference is bound to the element that holds the `Int`: in
`xs[0][0][f()] += 1`, to `xs[0]`.
:::

```pins
MojoGrimoire.Parse.targetCall 2093746185380047175

MojoGrimoire.Parse.bindTarget 16776619897335859227

MojoGrimoire.Parse.saveDestination 13912730154525202335

MojoGrimoire.Parse.genericIndexArg 13740909591431573889

MojoGrimoire.Parse.savesIndices 6600139317194820455

MojoGrimoire.Parse.intIndices 9780660089505867754

MojoGrimoire.Parse.placeRunsCall 7507280383140762262

MojoGrimoire.Parse.exprRunsCall 10868342440304102631

MojoGrimoire.Parse.anyRunsCall 13367656444485889751

MojoGrimoire.Parse.inElement 10098900668185722379

MojoGrimoire.Parse.indexStays 5031922692799223385

MojoGrimoire.Parse.indexLate 16054372146424356465

MojoGrimoire.Parse.getsReference 13622856785225628886

MojoGrimoire.Parse.variableIndex 13763125530212456806

MojoGrimoire.Parse.getterCalls 15075796348996784120

MojoGrimoire.Parse.getterCallsIn 12033236920168204997
```
