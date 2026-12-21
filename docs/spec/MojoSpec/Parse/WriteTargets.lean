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

:::readable MojoGrimoire.Parse.targetCall MojoGrimoire.Parse.refSubscript MojoGrimoire.Parse.bindTarget MojoGrimoire.Parse.lateElement MojoGrimoire.Parse.elementAfterValue MojoGrimoire.Parse.lateStore MojoGrimoire.Parse.movedKeys MojoGrimoire.Parse.movedArgs MojoGrimoire.Parse.movedPlace (pin := MojoGrimoire.Parse.saveDestination) (pin := MojoGrimoire.Parse.genericIndexArg)
*Rule: the destination of a write.* If a call supplies the base of a
destination, save the returned location once before the write, in the
same block. Thus `f(p).a += g()` runs `f` just once, even though the
operation both reads and writes the field. In `xs[f()] += g()`, `f` runs
once, before `g`, and the read and the write use the same index. So `f`
may change what it reads: with `c = range(2)`, `xs[next(c)] += 1` takes one
value from `c`. A subscript whose getter returns a reference, of a struct
that declares no `__setitem__`, is assigned through that reference, which
the getter's call returns before the value is evaluated: in
`g[bump(k)] = bump(k)` the getter runs between the two calls of `bump`.
So is one under a field or an element of the destination
(`refSubscript`): `h[p(0)].n = p(7)` and `l[p(0)][p(1)] = p(7)` call
`p(0)` and the getter before the rest of the destination and the value.

A range has no setter, so its index keeps the getter's type requirements
even when a reference call occurs in the destination. For example, a singleton
list literal cannot become an integer index by saving it in an integer
variable. An error in that index precedes an error in a following lane
index. Calls in the assigned value remain in their own operands.

A subscript read late whose element is an `Int` (`lateElement`), such as
`n[i]` or `s[i]` where the struct of `s` declares `__getitem__` and
`__setitem__`, is written by its setter. So `p op= e` is
$`p = p \mathbin{op} e` with the operator of the `Int`: its getter reads the
element as a literal of one `Int` on the left of the operator is read, after
the value, which is typed on its own, as in `x op= e` into an `Int`
(`lateStore`), and its setter then reads the index again. A value whose
type has only `__radd__` does not fit that operator. In `s[r[k]] += r[k]`, the getter of `r` in the value runs first,
then the one in the index, twice. A key saved from a call stands for that
call's temporary: a `var` parameter takes it by move (`movedKeys`), so when
the getter takes it `var`, as in `s[key()] += 1`, the setter's use of it is
a use of an uninitialized value.
:::

:::readable MojoGrimoire.Parse.inPlaceStruct MojoGrimoire.Parse.inPlaceThrough
*Rule: an in-place operator through a getter.* `s[i] op= e`, where the
struct of `s` declares `__getitem__` and `__setitem__` but the element is
not one that `lateElement` takes, or declares a getter alone that returns
a reference that may change, calls the element's in-place operator with
the getter's call `s[i]` passed `mut`: `+=` or `*=` of a `String`,
`__iadd__`, `__isub__` or `__imul__` of a struct, which it must declare,
or `Int`'s, to which the value converts. A getter that returns a mutable
reference, on `ref self` of a mutable base or on `mut self`, gives the
element, which the operator changes, and no setter runs; a getter that
returns a value gives a temporary that the setter stores back once the
operator is done. With a getter alone, the reference is located before the
value is evaluated: in `g[bump(k)] += bump(k)` the getter runs between the
two calls.
:::

:::readable MojoGrimoire.Parse.savesIndices MojoGrimoire.Parse.intIndices MojoGrimoire.Parse.placeRunsCall MojoGrimoire.Parse.exprRunsCall MojoGrimoire.Parse.anyRunsCall MojoGrimoire.Parse.indexStays MojoGrimoire.Parse.variableIndex MojoGrimoire.Parse.getsReference MojoGrimoire.Parse.getterCalls MojoGrimoire.Parse.getterCallsIn MojoGrimoire.Parse.lateBase MojoGrimoire.Parse.lateSave
*Rule: when indices are saved.* The indices of an augmented assignment are
saved when one of them runs a call: a function, a method, an initializer,
or an operator or a subscript of a struct, which are calls too. Then the
other indices are saved with it, in order, so that a later one cannot change
an earlier one. With $`i = 0`, `xs[i][f()] += 1` uses the old value of $`i`
even if `f` changes $`i`.

Two kinds of index are never saved (`indexStays`). A constant such as `1` or
`2 - 1` keeps the check of its value before the program runs. A subscript is
read late when its base is an `Int`, or a struct that declares both
`__getitem__` and `__setitem__` (`lateBase`): its index is an argument of the
getter that reads the element and of the setter that writes it, which read
it after the value. A place there, such as `i` in
`k[i] += f()`, stays. So when $`i` is a reference, the program is rejected if
`f` invalidates it. Of such an index, only what runs a call is saved
(`lateSave`): a call, once, before the value, by reference when it returns
one, and the indices of a place in it. A key of such a struct is saved with
its own type, whatever it is: in `s[name()] += 1`, `name` runs once. In `k[xs[i]][f()] += 1`, `xs[i]` is
read after the value, but with the old $`i`, as in `k[[xs[i]]][f()] += 1`,
whose literal is that element (`placeIndex`), and in `k[ys[g()]] += f()`, `g`
runs once, before `f`, and the element of `ys` is read after `f`. A
subscript read late in it stays too, with what runs a call in its own index
saved: in `k[z[g()]] += f()`, `g` runs once, and the getter of `z` twice,
once to read the element and once to write it. A subscript of a struct
with no setter is a call of its getter (`getsReference`): in
`k[g[0]] += f()`, the getter runs once, before `f`, and the reference that it
returns is read after `f`. If the getter returns a value, that value is
saved. The same holds for a subscript of a struct in the destination
itself (`getterCalls`): in `f(p)[0][i] += g()`, where the getter returns a
reference, the getter runs once, and the rest of the destination follows the
rules above.

When no index runs a call, none is saved, since evaluating them again has no
effect of its own. A subscript read late whose element is an `Int` saves
its indices too, as its getter gives the type of its element
(`lateElement`). Nothing is saved either when the destination has no type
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
the program is rejected. An element of an `Int` has no memory origin, nor
has a subscript of a struct read late, so the reference is bound to the
element that holds it: in `xs[0][0][f()] += 1`, to `xs[0]`.
:::

:::readable MojoGrimoire.Parse.eagerValue
*Definition: the value of a setter.* The value $`v` of $`q[i] = v` is
read as it is evaluated, before the getters of the subscripts read late
in $`i`, as Mojo does: a subscript read late there is a call of
its getter as a method.
:::

:::readable MojoGrimoire.Parse.eagerElems MojoGrimoire.Parse.eagerList MojoGrimoire.Parse.standing
*Rule: a literal that stands.* Where a literal initializes a list, an
array or an $`\mathsf{Int}` in a declaration of a variable, a typed discard, an
assignment or a `return` that gives its type, each of its elements is read in its turn, at any depth. So a subscript read late is a
call of its getter as a method there too: in
`var q: List[Int] = [g[1], bump(g.v)]`, the getter runs before `bump`.
A literal that gives a variable its type reads such a subscript late.
An element $`[e]` expected as an $`\mathsf{Int}`, whose element has that
type, stays a literal $`[e]_{\mathsf{Int}}` there and is built in its turn:
`var ys: List[Int] = [[x], inc(x)]` reads `x` before `inc` changes it.
Anywhere else, as in an argument, it is `e` itself.
:::

:::readable MojoGrimoire.Parse.keptLiteral
*Rule: a literal as the value of an element.* An element of an
$`\mathsf{Int}` takes its value as an argument of its setter. A literal
$`[e]` given to it stays a literal, which is an operation: it is done with
what $`e` reads before the setter reads the index.
:::

```pins
MojoGrimoire.Parse.targetCall 2093746185380047175

MojoGrimoire.Parse.bindTarget 18418689288971396482

MojoGrimoire.Parse.saveDestination 10851487444123663211

MojoGrimoire.Parse.genericIndexArg 13740909591431573889

MojoGrimoire.Parse.savesIndices 3731019510313048494

MojoGrimoire.Parse.intIndices 3441015465353571235

MojoGrimoire.Parse.placeRunsCall 7507280383140762262

MojoGrimoire.Parse.exprRunsCall 10868342440304102631

MojoGrimoire.Parse.anyRunsCall 13367656444485889751

MojoGrimoire.Parse.inElement 9587871648524030941

MojoGrimoire.Parse.indexStays 6718455909552790587

MojoGrimoire.Parse.getsReference 13622856785225628886

MojoGrimoire.Parse.variableIndex 13763125530212456806

MojoGrimoire.Parse.getterCalls 6506920266562068052

MojoGrimoire.Parse.getterCallsIn 16755933445429453457

MojoGrimoire.Parse.lateElement 11610898387660419357

MojoGrimoire.Parse.elementAfterValue 15106976024712614472

MojoGrimoire.Parse.lateStore 16159828767501377501

MojoGrimoire.Parse.lateBase 18081198105379239411

MojoGrimoire.Parse.lateSave 2664556409074611163

MojoGrimoire.Parse.movedKeys 1765935370434226428

MojoGrimoire.Parse.movedArgs 10301193913146636302

MojoGrimoire.Parse.movedPlace 4911437076163833239

MojoGrimoire.Parse.inPlaceStruct 6510883900369593154

MojoGrimoire.Parse.inPlaceThrough 11079593500387230824

MojoGrimoire.Parse.refSubscript 8951471228460035224

MojoGrimoire.Parse.eagerValue 16078156071042304583

MojoGrimoire.Parse.keptLiteral 3115194701495733093

MojoGrimoire.Parse.eagerElems 1675798900515978793

MojoGrimoire.Parse.eagerList 6816369364459151562

MojoGrimoire.Parse.standing 6761066919288675574
```
