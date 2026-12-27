import VersoManual
import MojoGrimoire.Elab.Assign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Elab.Assign`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Assignments: readable blocks" =>

:::moduleDocs
:::

An assignment evaluates the indices of its target, then its value, and
stores the value; the drops that end a statement follow it.

:::readable MojoGrimoire.Elab.topOperands MojoGrimoire.Elab.topDirect MojoGrimoire.Elab.topPlaces MojoGrimoire.Elab.topReads MojoGrimoire.Elab.topDrops MojoGrimoire.Elab.readsPointee MojoGrimoire.Elab.mayRefer MojoGrimoire.Elab.copiesLast MojoGrimoire.Elab.storeSplit MojoGrimoire.Elab.replacesField MojoGrimoire.Elab.dropsLast MojoGrimoire.Elab.beforeStore MojoGrimoire.Elab.keptSlots MojoGrimoire.Elab.storedSlots MojoGrimoire.Elab.dropGroups MojoGrimoire.Elab.dropsAfter MojoGrimoire.Elab.lateIndexSlots MojoGrimoire.Elab.dropsFirst MojoGrimoire.Elab.writeBack MojoGrimoire.Elab.writeTarget MojoGrimoire.Elab.indexTemps MojoGrimoire.Elab.topEarly MojoGrimoire.Elab.clearEarly MojoGrimoire.Elab.oldKept MojoGrimoire.Elab.elabAssignWith MojoGrimoire.Elab.elabAssign
*Definition: assignments.* In $`p = e`, the indices of $`p` are evaluated
before $`e`, and a value whose last use is one of them dies there, before
the value. An index into an $`\mathsf{Int}`, which the setter
reads after $`e`, keeps what it reads alive until the store
(`lateIndexSlots`). So in `k[w.n] = f()` and in `k[w.n][0] = f()`, $`w` dies
after the store. So does a temporary made in such an index (`indexTemps`),
unless a call that never returns keeps it. A getter read late in such an index
is called after $`e` too, and destroys what it last uses itself once its
arguments are read, before it is called, but not what the store reads of
$`e`, what another such index reads, or what a reference that it returns may
point into: `n[t[d.v]] = p(1)` destroys $`d` after `p` and before the getter
of $`t`, and `n[t[d.v]] = d.v` after that getter. When $`p` is an element of an
$`\mathsf{Int}`, a call in $`e` destroys what it last uses itself too, once it is
done.

A value that Mojo passes in registers, such as an $`\mathsf{Int}`, is stored
once it is there. What dies at the statement then dies in this order,
however it is declared (`dropGroups`):

1. the values that the operation at the top of $`e` last uses;
2. what the outermost index into an $`\mathsf{Int}` reads;
3. what the store reads of $`e`: the variable of a place, or what a
   reference that a call returns may point into (`storedSlots`);
4. what the other indices into an $`\mathsf{Int}` read, from the outside in;
5. the variable that holds $`p`.

An element of an element of an $`\mathsf{Int}`, `n[i][j]`, is written back: `n[i]` is read
into a temporary, which takes the value, and is then stored in $`n`. A getter
read late in $`i` is called once to read it, and called again for that. What
the first three groups hold, and what the indices between $`j` and $`i` read, dies
before the second call (`writeBack`, `writeTarget`), and what the getter last
uses dies at that call (`dropsFirst`). So `k[t[v.n]][w.n] = u.n` calls the
getter of $`t`, destroys $`w`, $`u` and $`v`, calls the getter again and destroys
$`t`. What the getter reads too dies after the store.

So `d.k[w.n] = u.n` destroys $`w`, $`u` and then $`d`, and
`k[v.n][w.n] = u.n` destroys $`w`, $`u` and then $`v`. A literal of one
element is an operation, so `d.k[w.n] = [u.n]` destroys $`u` first. Any
other value is built in $`p`. When $`p` is indexed, the parameters that
such a call last uses die after the store, with the statement's other
values, not once the call is done (`topEarly`, `clearEarly`): in
`ws[0] = r(a)`, where $`a` is a `var` parameter that `r` borrows, $`a`
dies after the store. The values that the operation at the top of
$`e` last uses then die with the statement's other values, in the order of
the owned slots. When that operation returns a reference, the store reads
what it may point into, so that dies after the others, together with the
variable that holds $`p`, in the order of the owned slots (`keptSlots`,
`dropsAfter`). In `cs[0] = same(a)`, the one of $`a` and $`cs` that was
declared last dies first. A part that a dying slot holds dies with it,
whichever group it is in.

When that operation reads the old value of
$`p` too, where it is, Mojo destroys it with them, not after them. It reads where they are the operands of an operator but `and` and
`or`, and those that a call or a method call takes by reference, the
receiver among them when the call evaluates it (`topOperands`); one it copies into a `var`
parameter dies once the operands are read, as before:

- the old value of a whole slot or of an assigned field, one of those
  operands or a place that one of them, a reference bound with `ref` or a
  call that returns a reference, may point into (`topReads`), not only
  read in an index, dies in the place of its slot among them, whether the
  statement destroys it or the operation does once done, and the new
  value, when it is not live after the statement, dies after them all, as
  does a variable that holds the assigned field and is not live after the
  statement, whole: its other parts stay live while the value is
  evaluated, even a parameter's. What a reference that the operation returns
  may point into dies together with them. A variable that dies before the
  store dies where the other rules put it;
- the old value of another field, one of those operands (`topPlaces`),
  dies in the place of that field's slot, right after its variable, or
  first when the function does not own the variable, as `self` in
  `__init__`;
- the old value of an element of a list, or of what a reference bound with
  `ref` points to, which those operands, not their indices, or the
  references they return use (`topDirect`), dies when the new value is
  stored, after them all.

Those that die with a whole slot, and those that die before the old value of
a field or an element, die once the value is made, before it is stored
(`beforeStore`). The
store destroys
the old value of a field or an element, unless the operation did; the rest
die after the statement. The same holds for a call that may raise
(`raisesAtTop`), whether it reads the old value or not. When any other
operation does not read the old value, or only a nested one does, the values
die after the statement, as before. While the store writes a proper part, the
variable and the parts above it stay live, so the part's new value dies
where its variable does.

When the operation at the top of $`e` is a call that returns a reference
(`returnsRef`), the store copies what the reference refers to, and what the
reference may refer to must live until then:

- the values that the reference cannot refer to die once the call is done,
  before the copy, and the old value of $`p` with them when only the call
  reads it: that of a whole slot in the place of its slot, and that of
  another field after them all (`replacesField`, `dropsLast`). In
  `a = first(b, a)`, where the reference can only refer to $`b`, the old $`a`
  dies, then $`b` is copied into $`a`, and then $`b` dies;
- when the reference may refer to $`p`, to a part of it or to what holds it
  (`mayRefer`), the copy is made first, apart from $`p`. Then all that the
  reference may refer to and that is used last dies, the old value of $`p`
  among it, and the copy moves into $`p`. So `a = either(b, a)` copies, then
  destroys the old $`a` and $`b`, the last declared first;
- when the reference may refer to $`p` and the copy only copies bits
  (`copiesLast`), the store makes the copy last, in $`p` itself. The values
  that the reference cannot refer to and that were declared after $`p` die
  first, then the old value of $`p`. All others die after the store. So
  `a = either(b, a)` destroys the old $`a`, copies $`b` and then destroys
  $`b`, in whichever order the two were declared.

When the statement may raise, the old value of $`p` must outlive $`e` if any
part of it is still read where the error goes (`oldKept`): $`p` then keeps it.
So `a = f(a)` in a `try` gives a `var` parameter of `f` a copy of $`a`, and
does not move $`a` there, when the handler, or what follows the `try`, reads
$`a`; once the call returns, the old value dies before the store. When nothing
reads $`a` after an error, it moves as at any last use. The old value of a
field always outlives $`e`, since its variable dies whole.

An assignment through a reference or a pointer, and one from the target of a
pointer (`readsPointee`), may read and write one value. The value is then
copied, also when it is a variable that nothing uses again: with
`p = Pointer(to=b)`, the statement `p[] = b` copies $`b`, destroys the old value
of $`b` and stores the copy. When the statement copies the target of a
reference or a pointer, the values that only this source may name die once the
copy is made, before the old value. A field that is copied and dies with the
variable that holds it dies in that variable, after the store.
:::

```pins
MojoGrimoire.Elab.topOperands 11369068568560482686

MojoGrimoire.Elab.topDirect 7311953869740628463

MojoGrimoire.Elab.topPlaces 17646070541181076857

MojoGrimoire.Elab.topReads 10586522573058088970

MojoGrimoire.Elab.topDrops 14128727219849332156

MojoGrimoire.Elab.storeSplit 14026173644100033141

MojoGrimoire.Elab.beforeStore 5838444273762088771

MojoGrimoire.Elab.keptSlots 1619958591476015919

MojoGrimoire.Elab.dropsAfter 7243756097705669432

MojoGrimoire.Elab.oldKept 12232253906782848437

MojoGrimoire.Elab.indexTemps 5009111194628056575

MojoGrimoire.Elab.elabAssignWith 15815315529109150352

MojoGrimoire.Elab.elabAssign 10561204056110601240

MojoGrimoire.Elab.lateIndexSlots 10664155774380241999

MojoGrimoire.Elab.storedSlots 2771574936613472632

MojoGrimoire.Elab.dropsFirst 3697746866822182814

MojoGrimoire.Elab.writeBack 1914191193157890254

MojoGrimoire.Elab.writeTarget 5318910763784728917

MojoGrimoire.Elab.dropGroups 13447897717813883277

MojoGrimoire.Elab.topEarly 612204020059583656

MojoGrimoire.Elab.clearEarly 7790957344425519749

MojoGrimoire.Elab.readsPointee 15594823945673659468


MojoGrimoire.Elab.mayRefer 4409813556330097546

MojoGrimoire.Elab.replacesField 2953605196572823143

MojoGrimoire.Elab.dropsLast 5049577415066682620

MojoGrimoire.Elab.copiesLast 8357046652764190268
```
