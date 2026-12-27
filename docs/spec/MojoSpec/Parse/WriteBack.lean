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

:::readable MojoGrimoire.Parse.BodyScope.elementsRead MojoGrimoire.Parse.BodyScope.lateNow
*Rule: the elements of a literal of an expected type.* When a type is expected
of a literal, as in `var v: List[T] = [s[i].t, r[j]]`, a whole subscript `r[j]`
is a value: its getter is called at its turn among the calls. After that the
places are copied and the getters of the fields are called, and then the fields
are read, so here the getter of `r` comes before that of `s`. In
`var v = [s[i].t, r[j]]`, and in a literal that is an argument, no type is
expected, and the getters are called from left to right.
:::

:::readable MojoGrimoire.Parse.TyEnv.readAgain MojoGrimoire.Parse.TyEnv.indexAgain MojoGrimoire.Parse.TyEnv.indicesAgain MojoGrimoire.Parse.TyEnv.takesIndex MojoGrimoire.Parse.BodyScope.readIndexFirst
*Rule: an index is read for each call.* The calls in an index run once. What the
index then names is read by each call of a getter or a setter that it is for,
so in `s[r[j].n].f = v` the getter of `r` is called twice. In `s[r[j]] = v` only
the setter reads the index, once, and so does the setter of a part with its last
index, as in `s[i][r[j]] = v`. A getter that takes its index into a `var`
parameter takes a value that was made for it, so `s[T(1)].f = v` is
`uninitializedUse`: nothing is left for the setter. A variable as the index is
copied for each call instead, as in `s[x].f = v`, and a value passed in
registers, such as an integer, stays. A setter that takes its index `mut` takes no
value made for it. Each of several indices follows this rule by
its own parameter.
:::

:::readable MojoGrimoire.Parse.BodyScope.augmentPart
*Rule: changing a part by an operator.* `s[i].f += v` evaluates `v`, copies
`s[i].f`, changes the copy and stores it back. When `v` is a field `r[j].n` of
another subscript, its getter comes before that of `s`, and the field is read
when the operator runs.
:::

:::readable MojoGrimoire.Parse.BodyScope.callChanging MojoGrimoire.Parse.BodyScope.readFirst MojoGrimoire.Parse.TyEnv.writesPart MojoGrimoire.Parse.TyEnv.changesSubscript MojoGrimoire.Parse.TyEnv.changesPart MojoGrimoire.Parse.TyEnv.operands MojoGrimoire.Parse.TyEnv.converts MojoGrimoire.Parse.TyEnv.wholeLate MojoGrimoire.Parse.TyEnv.libraryPart MojoGrimoire.Parse.TyEnv.textWriter MojoGrimoire.Parse.fixedElement
*Rule: a call that changes a part.* A part `s[i].f` may be given to a `mut`
parameter, or be the receiver of a method that changes it. The call first takes
the operands that it does not change: it converts them, copies those of `var`
parameters and calls the getters of the others. Then it copies the parts that it
changes, from left to right, and runs. Last, it stores the copies back, from
right to left. So `swap(s[1].n, s[2].n)` calls the getter for 1 and for 2, and
then stores at 2 before it stores at 1. All of this happens at the turn
of the call, before the operands on the right of it are evaluated. A method that changes
a whole `s[i]` follows this rule when the getter gives a value of the library, such as a
list in `s[i].append(v)`. The methods `write` and `write_string` of a `String` change it.
:::

:::readable MojoGrimoire.Parse.fixedCopy MojoGrimoire.Parse.TyEnv.changedCopy MojoGrimoire.Parse.BodyScope.storesBack
*Rule: a part of a subscript of a value.* A change of a part of `make()[i]`, by an assignment, by an
operator or by a call that changes its argument, is an error when the struct has a setter
beside a getter that returns a reference. It is `implicitCopy` when the value that the
getter names cannot be copied implicitly, and else `immutablePlace`.
:::

:::readable MojoGrimoire.Parse.Place.splits MojoGrimoire.Parse.Expr.splits MojoGrimoire.Parse.Expr.listSplits
*Definition: what holds a conditional.* An expression makes the value of a
conditional when it is one, or when one of its parts is, unless the
conditional is a reference to one of two places. What evaluates its operands
before it, because a conversion or a getter waits for them, is treated alike,
and so is a literal or a tuple whose elements are made in turns, in a program
that can see the order of its copies and moves,
and so is a call that gives a pointer to a value that no variable holds, or that
changes a part of a subscript, one of the library whose arguments run in
another order than that of its parameters, and a list that a loop makes
(`TyEnv.gathers`). A `^` after a tuple of places or after braces is an error and
evaluates nothing (`TyEnv.placeless`). A chain of comparisons makes its value in the same way.
:::

```pins
MojoGrimoire.Parse.TyEnv.libraryPart 8392424571969606234

MojoGrimoire.Parse.TyEnv.textWriter 16183646838424015927

MojoGrimoire.Parse.fixedElement 7607874388319053082

MojoGrimoire.Parse.TyEnv.takenTy 11945359695724970363

MojoGrimoire.Parse.BodyScope.storePart 598906162410529613

MojoGrimoire.Parse.BodyScope.assignPart 12928369377772521325

MojoGrimoire.Parse.BodyScope.storedValue 2331539238399616289

MojoGrimoire.Parse.BodyScope.valueNow 10769227737150925599

MojoGrimoire.Parse.TyEnv.readAgain 3013297905520832165

MojoGrimoire.Parse.TyEnv.indexAgain 871542541051658314

MojoGrimoire.Parse.TyEnv.takesIndex 4697203542874447401

MojoGrimoire.Parse.BodyScope.elementsRead 12319692176406247824

MojoGrimoire.Parse.BodyScope.augmentPart 7172555826967201045

MojoGrimoire.Parse.BodyScope.callChanging 2106986815868875476

MojoGrimoire.Parse.BodyScope.readFirst 2255712049013558852

MojoGrimoire.Parse.TyEnv.writesPart 12511032761453936917

MojoGrimoire.Parse.TyEnv.changesPart 10854831465235662624

MojoGrimoire.Parse.TyEnv.operands 12318564014102505273

MojoGrimoire.Parse.TyEnv.converts 8843967811047862613

MojoGrimoire.Parse.TyEnv.wholeLate 12563819735424986104

MojoGrimoire.Parse.TyEnv.indicesAgain 203062835609383433

MojoGrimoire.Parse.BodyScope.readIndexFirst 12398231185100884054

MojoGrimoire.Parse.Place.splits 11925069291733630814

MojoGrimoire.Parse.Expr.splits 13896329096260725376

MojoGrimoire.Parse.Expr.listSplits 1848707800825423231

MojoGrimoire.Parse.BodyScope.lateNow 17961426880735222032

MojoGrimoire.Parse.TyEnv.changesSubscript 1734878326488391836

MojoGrimoire.Parse.fixedCopy 8258015111645334012

MojoGrimoire.Parse.TyEnv.changedCopy 9504446964843109229

MojoGrimoire.Parse.BodyScope.storesBack 10371238026451192287
```
