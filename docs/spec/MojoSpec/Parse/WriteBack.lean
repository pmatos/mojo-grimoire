import VersoManual
import MojoGrimoire.Parse.WriteBack
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Changing a part of a subscript" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.BodyScope.storePart
*Rule: storing a part.* When a struct has a getter that gives a value and a
setter, `s[i].f = v` changes a copy and stores it:
```
var t = s[i]
t.f = v
s[i] = t^
```
The getter is called once and the setter once. The old value of the field dies
as soon as the copy is made. When `s[i].g.f` is what changes, `s[i].g` is
copied, changed, and then stored in the same way, so the getter of `s` is called
twice and the setter once. A field that cannot be copied is `implicitCopy` there.
:::

:::readable MojoGrimoire.Parse.BodyScope.assignPart MojoGrimoire.Parse.BodyScope.storedValue MojoGrimoire.Parse.BodyScope.valueNow MojoGrimoire.Parse.TyEnv.takenTy
*Rule: assigning a part.* In `s[i].f = v`, the calls in the indices come first,
and then `v` is made, when it is what a call or an operation gives, a
literal, a whole subscript `r[j]`, or a value that has to be converted. A place
is read once the getter of `s` has run, and so is a transfer `x^`. In
`s[i][j] = r[k].f` the value is an operand of a setter, so the getter of `r`
comes before that of `s`; in `s[i].f = r[k].f` it comes after it.
The value is expected to have the type of the part, or for `s[i] = v` the type
that the getter gives, so `s[s[1]] = [2]` stores the integer 2. The elements of
a literal run in their turn.
:::

:::readable MojoGrimoire.Parse.readAgain MojoGrimoire.Parse.indexAgain
*Rule: an index is read for each call.* The calls in an index run once. What the
index then names is read by each call of a getter or a setter that it is for,
so in `s[r[j].n].f = v` the getter of `r` is called twice. In `s[r[j]] = v` only
the setter reads the index, once.
:::

:::readable MojoGrimoire.Parse.BodyScope.augmentPart
*Rule: changing a part by an operator.* `s[i].f += v` evaluates `v`, copies
`s[i].f`, changes the copy and stores it back. When `v` is a field `r[j].n` of
another subscript, its getter comes before that of `s`, and the field is read
when the operator runs.
:::

:::readable MojoGrimoire.Parse.BodyScope.callChanging MojoGrimoire.Parse.BodyScope.readFirst MojoGrimoire.Parse.TyEnv.writesPart MojoGrimoire.Parse.TyEnv.changesPart MojoGrimoire.Parse.TyEnv.operands MojoGrimoire.Parse.TyEnv.converts MojoGrimoire.Parse.TyEnv.wholeLate
*Rule: a call that changes a part.* A part `s[i].f` may be given to a `mut`
parameter, or be the receiver of a method that changes it. The call first takes
the operands that it does not change: it converts them, copies those of `var`
parameters and calls the getters of the others. Then it copies the parts that it
changes, from left to right, and runs. Last, it stores the copies back, from
right to left. So `swap(s[1].n, s[2].n)` calls the getter for 1 and for 2, and
then stores at 2 before it stores at 1. All of this happens at the turn
of the call, before the operands on the right of it are evaluated.
:::

```pins
MojoGrimoire.Parse.TyEnv.takenTy 11945359695724970363

MojoGrimoire.Parse.BodyScope.storePart 365801383310792931

MojoGrimoire.Parse.BodyScope.assignPart 3157437553382749685

MojoGrimoire.Parse.BodyScope.storedValue 2331539238399616289

MojoGrimoire.Parse.BodyScope.valueNow 10769227737150925599

MojoGrimoire.Parse.readAgain 8936795188030784896

MojoGrimoire.Parse.indexAgain 14360885184839563638

MojoGrimoire.Parse.BodyScope.augmentPart 6949526853450097854

MojoGrimoire.Parse.BodyScope.callChanging 5118434632728039340

MojoGrimoire.Parse.BodyScope.readFirst 2255712049013558852

MojoGrimoire.Parse.TyEnv.writesPart 3203279783381958322

MojoGrimoire.Parse.TyEnv.changesPart 10854831465235662624

MojoGrimoire.Parse.TyEnv.operands 8858180085918408146

MojoGrimoire.Parse.TyEnv.converts 8843967811047862613

MojoGrimoire.Parse.TyEnv.wholeLate 12563819735424986104
```
