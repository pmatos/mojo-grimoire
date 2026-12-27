import VersoManual
import MojoGrimoire.Parse.GetterCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Which getter and which setter a place calls: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.answersName
*Definition: the attributes that a method answers.* In $`p.x`, a field or a
method $`x` of the struct of $`p` always comes first. Without one, `__getattr__`
or `__setattr__` answers, if the struct declares one of them.
:::

:::readable MojoGrimoire.Parse.declaresSeveral
*Definition: a method declared several times.* The struct of a place may have several declarations of one
method.
:::

:::readable MojoGrimoire.Parse.TyEnv.typeAttribute?
*Rule: an attribute of a type.* `S.x`, where the struct `S` has no member $`x`, is what its
static `__getattr__` gives for the name. A `__getattr__` that is not static would take the
type for `self`, which is `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.givenByTrait MojoGrimoire.Parse.lacksCopy
*Definition: names that `__getattr__` is not asked for.* A method that a struct has from a
trait of the library is a member: `__eq__` and `__ne__` from `Equatable`, `__hash__` from
`Hashable`, and the four orderings from `Comparable`. So is `copy` where values of the struct
can be copied. Any other name of a method that the struct lacks, `a.__add__(b)` too, is an
attribute whose value is called.
:::

:::readable MojoGrimoire.Parse.TyEnv.changingGetter
*Rule: a getter that returns its index.* With `def __getitem__(self, ref k: Int) -> ref [k] Int` and a
`__setitem__` beside it, `s[k] += 1` changes the variable `k`, and no setter runs. Where `k` may not change, as
in `s[k + 1] += 1`, the setter stores the new value. Of several places that the origin names each must be one that
may change.
:::

:::readable MojoGrimoire.Parse.TyEnv.getterCall MojoGrimoire.Parse.TyEnv.getterArgument MojoGrimoire.Parse.TyEnv.getterSelf MojoGrimoire.Parse.TyEnv.getterBuild MojoGrimoire.Parse.TyEnv.boundGetter
*Rule: the getter of a place.* `q[i]` calls the `__getitem__` of the struct of
$`q` that fits the index best, by the rule of any call of a method with
overloads or a type parameter, and `q.x` calls `__getattr__` with the name as a
string literal. A parameter that is left out takes its default value. A getter
that takes its own `self` is given the value itself, when no variable holds it.
In `q[i, j]` each index is an argument for the parameter that it is bound to, and
of several getters the one that fits these arguments best is called. A getter
beside a setter is called when its value is used, after the later arguments of
the call.
An index `[k]` for a number is a value made for the call where the setter takes it `mut`, so nothing can
change through it: `bump(g[[k]])` is `immutablePlace`.
:::

:::readable MojoGrimoire.Parse.TyEnv.storedIndex
*Rule: the index of an assignment.* `q[i] = e` types $`e` against what the getter gives, so
$`i` becomes a value of the type of the getter's parameter first. Where that
is a `ref` parameter, the setter takes the value that this makes, or a copy of it, and an
index that a getter gives is found before $`e` is evaluated. No reference names an element of
an `Int`, so `q[k[0]] = e` is `immutablePlace` there when the setter takes its index `mut`.
:::

:::readable MojoGrimoire.Parse.setterValue
*Rule: a tuple that a setter stores.* The elements of a tuple in parentheses become those of
the setter's parameter: `d[k] = (5, 6)` may store a `Tuple[Float64, Int]`.
:::

:::readable MojoGrimoire.Parse.TyEnv.setterCall
*Rule: the setter of a place.* Among several setters, `q[i] = e` calls the one
that fits the index and the value best.
:::

:::readable MojoGrimoire.Parse.fixedIndex
*Definition: a fixed index.* A constant, or the name of an attribute, is known
before the program runs, so that evaluating it does nothing.
:::

```pins
MojoGrimoire.Parse.TyEnv.typeAttribute? 7705184578846297231

MojoGrimoire.Parse.givenByTrait 14055527745425640381

MojoGrimoire.Parse.lacksCopy 12646416001364635703

MojoGrimoire.Parse.answersName 1561910183646084387

MojoGrimoire.Parse.TyEnv.getterCall 1705963982224872229

MojoGrimoire.Parse.TyEnv.getterSelf 11028570763838146369

MojoGrimoire.Parse.TyEnv.boundGetter 17514868545361294141

MojoGrimoire.Parse.TyEnv.getterArgument 2650427786862354796

MojoGrimoire.Parse.TyEnv.setterCall 15783267735893533554

MojoGrimoire.Parse.fixedIndex 8879325866665881253

MojoGrimoire.Parse.TyEnv.getterBuild 7729636725407200329

MojoGrimoire.Parse.TyEnv.storedIndex 13691367296664109890

MojoGrimoire.Parse.setterValue 10750037315035677007

MojoGrimoire.Parse.declaresSeveral 12426277588317994605

MojoGrimoire.Parse.TyEnv.changingGetter 12656110550143052619
```
