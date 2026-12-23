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
*Rule: the destination of a write.* If a call that returns a reference
supplies the base of a destination, save the returned location once
before the write, in the same block. So is the place that a conditional
chooses: `(x if c else y) += g()` evaluates `c` once, before `g`. A call that returns a value gives a
temporary that cannot be changed, and is left in the destination, which
the write then rejects: `mk(1).n = 5` is `immutablePlace`. When `f`
returns a reference, `f(p).a += g()` runs `f` just once, even though the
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
There the getter supplies the reference even where the struct declares a
setter: `d[k].n = v` changes the value in the dictionary.

A range has no setter, so its index keeps the getter's type requirements
even when a reference call occurs in the destination. For example, a singleton
list literal cannot become an integer index by saving it in an integer
variable. An error in that index precedes an error in a following lane
index. Calls in the assigned value remain in their own operands.

A subscript read late whose element is a number (`lateElement`), such as
`n[i]` or `s[i]` where the struct of `s` declares `__getitem__` and
`__setitem__`, is written by its setter. So `p op= e` is
$`p = p \mathbin{op} e` with the operator of the number: its getter reads the
element as a literal of one number on the left of the operator is read, after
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
the in-place method of a struct, which it must declare,
or a number's (`MojoGrimoire.Check.numInPlace`), to which the value converts. A getter that returns a mutable
reference, on `ref self` of a mutable base or on `mut self`, gives the
element, which the operator changes, and no setter runs; a getter that
returns a value gives a temporary that the setter stores back once the
operator is done. With a getter alone, the reference is located before the
value is evaluated: in `g[bump(k)] += bump(k)` the getter runs between the
two calls.
:::

:::readable MojoGrimoire.Parse.savesIndices MojoGrimoire.Parse.intIndices MojoGrimoire.Parse.placeRunsCall MojoGrimoire.Parse.exprRunsCall MojoGrimoire.Parse.anyRunsCall MojoGrimoire.Parse.indexStays MojoGrimoire.Parse.variableIndex MojoGrimoire.Parse.getsReference MojoGrimoire.Parse.setsSubscript MojoGrimoire.Parse.writtenCalls MojoGrimoire.Parse.writesThrough MojoGrimoire.Parse.getterCalls MojoGrimoire.Parse.getterCallsIn MojoGrimoire.Parse.lateBase MojoGrimoire.Parse.lateSave
*Rule: when indices are saved.* The indices of an augmented assignment are
saved when one of them runs a call: a function, a method, an initializer,
or an operator or a subscript of a struct, which are calls too. Then the
other indices are saved with it, in order, so that a later one cannot change
an earlier one. With $`i = 0`, `xs[i][f()] += 1` uses the old value of $`i`
even if `f` changes $`i`.

Two kinds of index are never saved (`indexStays`). A constant such as `1` or
`2 - 1` keeps the check of its value before the program runs. A subscript is
read late when its base is a number, or a struct that declares both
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
effect of its own. A subscript read late whose element is a number saves
its indices too, as its getter gives the type of its element
(`lateElement`). Nothing is saved either when the destination has no type
or an index is not an integer, since the write is then rejected for that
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
MojoGrimoire.Parse.targetCall 13850750754608630769

MojoGrimoire.Parse.bindTarget 9577950271520718226

MojoGrimoire.Parse.saveDestination 14100079108243466380

MojoGrimoire.Parse.genericIndexArg 15788135673309832092

MojoGrimoire.Parse.savesIndices 12069769460793380870

MojoGrimoire.Parse.intIndices 13606429134506947076

MojoGrimoire.Parse.placeRunsCall 4220768538867406399

MojoGrimoire.Parse.exprRunsCall 10413759150024202468

MojoGrimoire.Parse.anyRunsCall 3700036221347523856

MojoGrimoire.Parse.inElement 16128143565911293704

MojoGrimoire.Parse.indexStays 667485472506156489

MojoGrimoire.Parse.getsReference 17662692129691384165

MojoGrimoire.Parse.variableIndex 2785626162850255632

MojoGrimoire.Parse.getterCalls 14693188222822317750

MojoGrimoire.Parse.getterCallsIn 5344286816384398807

MojoGrimoire.Parse.lateElement 5205248974833856642

MojoGrimoire.Parse.elementAfterValue 826615383972758111

MojoGrimoire.Parse.lateStore 10931179568155429279

MojoGrimoire.Parse.lateBase 197960716116769543

MojoGrimoire.Parse.lateSave 18320752891006296665

MojoGrimoire.Parse.movedKeys 17999653556617565121

MojoGrimoire.Parse.movedArgs 5162879761378436921

MojoGrimoire.Parse.movedPlace 6898935761014254275

MojoGrimoire.Parse.inPlaceStruct 16685082875728419362

MojoGrimoire.Parse.inPlaceThrough 6331799769601787341

MojoGrimoire.Parse.refSubscript 10470820088658562183

MojoGrimoire.Parse.keptLiteral 11894806174459780992

MojoGrimoire.Parse.eagerElems 9736311119563269400

MojoGrimoire.Parse.eagerList 9841241705348006618

MojoGrimoire.Parse.standing 17622393737211201234

MojoGrimoire.Parse.setsSubscript 17403089798196950656

MojoGrimoire.Parse.writtenCalls 7268876816577556602

MojoGrimoire.Parse.writesThrough 11849041177925604552
```
