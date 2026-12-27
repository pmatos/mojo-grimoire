import VersoManual
import MojoGrimoire.Elab.CopyDrops
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The order of a call's copies" =>

:::moduleDocs
:::

In `gv(y, x[0])`, suppose `gv` takes its first argument by `var`
and the type of `x` declares a setter. If the copy is the last use of
`y`, the original dies before the getter runs. The copy lives on in
`gv`. Without a setter, the getter runs as the argument is evaluated,
before the original dies.

In `iv(g.n, c)`, suppose `iv` takes an `Int` and then a `var` struct.
The call copies `c` first and reads `g.n` afterwards. If both are last
uses, `c` dies before `g`, although `g.n` is written first.

:::readable MojoGrimoire.Elab.Load MojoGrimoire.Elab.operandLoads MojoGrimoire.Elab.pendingLoads MojoGrimoire.Elab.copiesFirst
A call loads its operands once all of them are evaluated. It makes the
copies and builds the literals first, in operand order, and reads the
plain places after them, also in operand order. A reflected operator
takes its right operand first. What the call last uses in these loads
dies in the order of the loads. A variable that several operands load
dies at the last of them: `f(v.n, w.n, v.n)` destroys `w` and then `v`.
A late getter whose value a `ref` parameter takes is called before all the copies.
A literal loads its elements one by one, so `f(a, b, [a.n, b.n])` destroys
`a` and then `b`. A returned reference that may point into several
variables is one load. What it last uses dies in the order of the owned
slots: the `var` parameters before the local variables, each the last
declared first. A late getter that returns a reference runs before the
plain places are read, but what the reference points into is read with
them, or with the copies if it fills a `var` parameter. So
`f(z[0], b)`, where both parameters are `var` ones, copies from `z` and
then from `b`.

A call of a function value follows the same rule, as in `g(a.n, b)` after
`var g = f`, and so do its literals and late getters below.
:::

:::readable MojoGrimoire.Elab.loadsGetter MojoGrimoire.Elab.beforeFirst
A subscript read late can supply an operand directly, through a
temporary or inside a literal. If its index also calls a late getter,
the innermost getter runs first. The originals due for destruction
pass to that first getter.
:::

:::readable MojoGrimoire.Elab.GetterPlan MojoGrimoire.Elab.getterPlan
*Definition: the drops of a getter read late.* A subscript read late, or an
element of an `Int` read late, destroys what it last uses when its getter
is called: what is due to die there and the getter reads dies after the
call, and what is due and the getter does not read dies before it, unless
a getter among its arguments reads late, which then receives it. Its
arguments are evaluated with the slots that the later operands and the
getter use live.
:::

:::readable MojoGrimoire.Elab.ElemPlan MojoGrimoire.Elab.elemPlan MojoGrimoire.Elab.elemOut
*Definition: the drops of an element of an `Int` read late.* Its getter
reads its base by reference and its index by value once every operand is
evaluated, with the drops of any getter (`getterPlan`); those after it are
split as an operation's last drops are, and the temporaries of its index
die after the element is read, unless they stay (`keepBlock`). It reads its base before its index, so
what the base last uses dies before what the index last uses, both once
the element is read: `print(w.n[d.v])` destroys $`w`, then $`d`. What its index and the indices of its base
both read lives until the element is read: its base, itself an element
read late, reads its own index again once the element is stored back, so
in `inc(n[z[1]][z[2]], 5)` the element does not destroy `z`.
:::

:::readable MojoGrimoire.Elab.mergeDrops MojoGrimoire.Elab.elementDrops
A literal loads its elements one by one, in order. A plain element is
read in its turn, and a late getter among the elements runs in its turn.
So what only the elements before a getter read dies before that getter
runs: `[a.n, q[0]]` destroys `a` and then calls the getter of `q`. A
value that a later element also reads lives until that element is
loaded. What a reference returned by a getter of the literal may point
into lives until the literal reads that reference, once every element
is loaded. These releases join, entry by entry, those that the
literal passes to its first getter for the copies before it.
:::

:::readable MojoGrimoire.Elab.copyInputs MojoGrimoire.Elab.releasesCopies MojoGrimoire.Elab.copyGroups MojoGrimoire.Elab.refFirst MojoGrimoire.Elab.copyDrops
A method taking its receiver by value may copy it first. A call may
copy arguments into `var` parameters, or into those struct fields of a
`@fieldwise_init` construction that `MojoGrimoire.Check.copiedField`
selects. Consider these copies in operand order,
or by their turns when they have some,
counting each source at its last copy. The next late getter releases
the originals in that order, but one that is called before the copies, since
a `ref` parameter takes its value, releases none (`refFirst`). In `f(x[0], y, z[0])` a last copy of `y`
therefore ends its lifetime between the two getters. A literal releases
the originals of the copies before it too, before its own elements are
read. A literal inside it releases them first, as in `f(a, [[b.n, 7]])`.
An original that the literal reads itself dies with its elements. The
literal that a subscript assignment assigns releases none, since it is
built in its own turn. The receiver of a
getter that returns a reference must survive its call. An index passed by value need only survive
the read of that index. A getter that still needs a copied source
releases it at its own last use, even in a nested index. A later use,
including a plain argument read
after the getters, keeps the source alive. Only originals that would
otherwise die on entry to the call may die at a getter.
:::

:::readable MojoGrimoire.Elab.copyDrops_nil MojoGrimoire.Elab.beforeFirst_excludes MojoGrimoire.Elab.copyDrops_excludes
If there are no originals to release at entry, none pass to a getter.
A slot excluded from destruction at call entry is excluded from all
these earlier releases. Passing releases to a nested getter also
preserves the exclusion.
:::

:::readable MojoGrimoire.Elab.droppedIn MojoGrimoire.Elab.droppedList
*Definition: what an explicit expression destroys.* The slots that the
drops of an explicit expression, or list of operands, name, at every
depth, also inside the argument of $`\mathsf{List}[u](e)`.
:::

```pins
MojoGrimoire.Elab.droppedIn 10190014430479763420

MojoGrimoire.Elab.droppedList 16978510882480872259

MojoGrimoire.Elab.loadsGetter 11808699700908364206

MojoGrimoire.Elab.beforeFirst 9185661643554030649

MojoGrimoire.Elab.copyInputs 13484414938526397842

MojoGrimoire.Elab.copyGroups 6303126468581654028

MojoGrimoire.Elab.copyDrops 18235375833309207470

MojoGrimoire.Elab.copyDrops_nil 15015801302710908953

MojoGrimoire.Elab.beforeFirst_excludes 10890311514765748371

MojoGrimoire.Elab.copyDrops_excludes 4494808213209662577

MojoGrimoire.Elab.pendingLoads 12217339394228479341

MojoGrimoire.Elab.copiesFirst 14232575363358465400

MojoGrimoire.Elab.releasesCopies 437167079838333737

MojoGrimoire.Elab.operandLoads 10823153579561849561

MojoGrimoire.Elab.Load 6411881363393443119

MojoGrimoire.Elab.mergeDrops 18002772556141825151

MojoGrimoire.Elab.elementDrops 12321698762288051914

MojoGrimoire.Elab.ElemPlan 1311585323429185142

MojoGrimoire.Elab.elemPlan 3096529600535973035

MojoGrimoire.Elab.elemOut 16892715659851470

MojoGrimoire.Elab.GetterPlan 10411029511250513674

MojoGrimoire.Elab.getterPlan 11376855370422540703

MojoGrimoire.Elab.refFirst 8619172350071072911
```
