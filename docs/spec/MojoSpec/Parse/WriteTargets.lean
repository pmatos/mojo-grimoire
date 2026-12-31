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

:::readable MojoGrimoire.Parse.refSubscript MojoGrimoire.Parse.slicesChoice MojoGrimoire.Parse.bindTarget MojoGrimoire.Parse.savedValue MojoGrimoire.Parse.lateElement MojoGrimoire.Parse.elementAfterValue MojoGrimoire.Parse.lateStore MojoGrimoire.Parse.movedKeys MojoGrimoire.Parse.movedArgs MojoGrimoire.Parse.movedPlace (pin := MojoGrimoire.Parse.saveDestination) (pin := MojoGrimoire.Parse.genericIndexArg)
*Rule: the destination of a write.* If a call that returns a reference
supplies the base of a destination, save the returned location once
before the write, in the same block. So is the place that a conditional
chooses: `(x if c else y) += g()` evaluates `c` once, before `g`. So is a
slice of such a place, as in `(xs if c else ys)[1:][0] = g()`. A call that returns a value gives a
temporary that cannot be changed, and is left in the destination, which
the write then rejects: `mk(1).n = 5` is `immutablePlace`. When `f`
returns a reference, `f(p).a += g()` runs `f` just once, even though the
operation both reads and writes the field. In `xs[f()] += g()`, `f` runs
once, before `g`, and the read and the write use the same index. A temporary in
the index ends there: `xs[T(1).n] += g()` destroys the `T` before `g` runs. So `f`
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
(`lateStore`), and its setter then reads the index again. When the element has
another number type and the value runs a call, the value is made first and kept. A value whose
type has only `__radd__` does not fit that operator. In `s[r[k]] += r[k]`, the getter of `r` in the value runs first,
then the one in the index, twice. A key saved from a call stands for that
call's temporary: a `var` parameter takes it by move (`movedKeys`), so when
the getter takes it `var`, as in `s[key()] += 1`, the setter's use of it is
a use of an uninitialized value. A number is copied instead, so there the setter may use it. A `mut` parameter does not take it at all.
:::

:::readable MojoGrimoire.Parse.inPlaceCall
*Rule: an in-place operator on a struct.* `a op= b` is the call of the method
that `op=` names on `a`, such as `a.__iadd__(b)`, chosen among its overloads as any
call is, and nothing else: `b` has no reflected form of it, and `a = a op b`
does not stand in for it. The error of a struct without the method comes before that of
a member `b` of the expected type.
:::

:::readable MojoGrimoire.Parse.inPlaceStruct MojoGrimoire.Parse.inPlaceThrough MojoGrimoire.Parse.partGetter
*Rule: an in-place operator through a getter.* `s[i] op= e`, where the
struct of `s` declares `__getitem__` and `__setitem__` but the element is
not one that `lateElement` takes, or declares a getter alone that returns
a reference that may change, calls the element's in-place operator with
the getter's call `s[i]` passed `mut`: `+=` or `*=` of a `String` or a list,
the in-place method of a struct, which it must declare,
or a number's (`MojoGrimoire.Check.numInPlace`), to which the value converts. A getter that returns a mutable
reference, on `ref self` of a mutable base or on `mut self`, gives the
element, which the operator changes, and no setter runs; a getter that
returns a value gives a temporary that the setter stores back once the
operator is done. A reference that may not change is copied into such a
temporary, so its type must be implicitly copyable. With a getter alone, the reference is located before the
value is evaluated: in `g[bump(k)] += bump(k)` the getter runs between the
two calls.
:::

:::readable MojoGrimoire.Parse.savesIndices MojoGrimoire.Parse.intIndices MojoGrimoire.Parse.indexStays MojoGrimoire.Parse.variableIndex MojoGrimoire.Parse.getsReference MojoGrimoire.Parse.setsSubscript MojoGrimoire.Parse.writtenCalls MojoGrimoire.Parse.writesThrough MojoGrimoire.Parse.getterCalls MojoGrimoire.Parse.getterCallsIn MojoGrimoire.Parse.getterCallsInAll MojoGrimoire.Parse.lateBase MojoGrimoire.Parse.lateSave
*Rule: when indices are saved.* The indices of an augmented assignment are
saved when one of them runs a call: a function, a method, an initializer,
or an operator or a subscript of a struct, which are calls too. Then the
other indices are saved with it, in order, so that a later one cannot change
an earlier one. With $`i = 0`, `xs[i][f()] += 1` uses the old value of $`i`
even if `f` changes $`i`.

Two kinds of index are never saved (`indexStays`). A constant such as `1` or
`2 - 1` keeps the check of its value before the program runs. A subscript is
read late when its base is a number, or a struct that declares both
`__getitem__` and `__setitem__` (`lateBase`), and so is an attribute that
`__getattr__` and `__setattr__` answer, whose name is a constant: its index is an argument of the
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

```pins
MojoGrimoire.Parse.bindTarget 17682293274676690114

MojoGrimoire.Parse.savesIndices 12069769460793380870

MojoGrimoire.Parse.intIndices 1702634434930503054

MojoGrimoire.Parse.inElement 7022638683009848505

MojoGrimoire.Parse.indexStays 9788415492925446660

MojoGrimoire.Parse.getsReference 16698851786412880870

MojoGrimoire.Parse.variableIndex 12887260644426164317

MojoGrimoire.Parse.getterCalls 7451823882966850209

MojoGrimoire.Parse.getterCallsIn 5211416216145340265

MojoGrimoire.Parse.lateElement 17569805807829425295

MojoGrimoire.Parse.elementAfterValue 14475466468648047812

MojoGrimoire.Parse.lateStore 10931179568155429279

MojoGrimoire.Parse.lateBase 5101798957285132128

MojoGrimoire.Parse.partGetter 5336134482175344878

MojoGrimoire.Parse.lateSave 18320752891006296665

MojoGrimoire.Parse.movedKeys 17999653556617565121

MojoGrimoire.Parse.movedArgs 6006168684863110724

MojoGrimoire.Parse.movedPlace 6898935761014254275

MojoGrimoire.Parse.inPlaceStruct 1886211704370168373

MojoGrimoire.Parse.inPlaceThrough 12125839982435074169

MojoGrimoire.Parse.inPlaceCall 3495695606813325179

MojoGrimoire.Parse.refSubscript 10470820088658562183

MojoGrimoire.Parse.savedValue 15580445187226304469

MojoGrimoire.Parse.setsSubscript 7732204628765424564

MojoGrimoire.Parse.writtenCalls 7268876816577556602

MojoGrimoire.Parse.writesThrough 11849041177925604552

MojoGrimoire.Parse.saveDestination 14100079108243466380

MojoGrimoire.Parse.genericIndexArg 5120624866204708582

MojoGrimoire.Parse.getterCallsInAll 10112638970504079672

MojoGrimoire.Parse.slicesChoice 1121464115208825656
```
