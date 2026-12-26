import VersoManual
import MojoGrimoire.Parse.BindCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.BindCalls` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Binding every call of a statement: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.bindBinary
*Rule: operators.* An operator gives its operands by position, so a keyword-only
parameter of the method that it calls is not filled. `and` and `or` ask each operand for
its own truth and give none of them to a method.
:::

:::readable MojoGrimoire.Parse.bindPlace MojoGrimoire.Parse.bindExpr MojoGrimoire.Parse.bindList MojoGrimoire.Parse.bindCalls MojoGrimoire.Parse.bindsIndex MojoGrimoire.Parse.staticGetter
*Rule: nested calls.* The calls within the arguments of a call bind before it
does, and those within a subscript before the subscript. A field or a method
that the struct of its value lacks is then an attribute that `__getattr__`
answers, if the struct declares it, and what the attribute gives is called. A static
`__getitem__` does not take a value that a call gives. Once the receiver and
the arguments of `p.m(e^*)` are bound, a constructor, a copy or an operator
called by its name becomes what the section on members called by their names
says, also as a statement of its own. A transfer `f(e^*)^` becomes what the
section on transfers of whole values says.
:::

:::readable MojoGrimoire.Parse.bindMade
*Rule: new values.* A call, a list literal and a constructor of a list become what
the sections on their keywords say.
:::

:::readable MojoGrimoire.Parse.bindGiven
*Rule: the value given to a variable.* In a declaration and in an assignment,
a transfer of a whole value is kept until the statement is read, since it moves the
value once more. A conditional that chooses one of two variables of a view
gives a copy of that view.
:::

:::readable MojoGrimoire.Parse.calledField
*Rule: a field that is called.* `p.m(…)`, where `m` is a field and not a method, calls the value of the field. When
that value takes any number of arguments, the call binds its arguments as one of the `__call__` of `p.m`.
:::

:::readable MojoGrimoire.Parse.bindCalled
*Rule: calls of a value of a struct.* A call of a value whose struct has
several `__call__`, one with a type parameter, one with a default value, a static one, or
one that returns a reference is the call of that method by its name, and is resolved as such.
:::

:::readable MojoGrimoire.Parse.bracketsOf MojoGrimoire.Parse.bindSort
*Rule: `sort[…](xs)`.* The brackets may give `stable`, a `Bool` that says whether
equal elements keep their order, and `T`, the type of the elements, both by
keyword. Anything else in them is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.bindPrefetch
*Rule: `prefetch[o](p)`.* Its argument is bound as that of any other call. When the options
$`o` say that the program will write, another function runs, whose pointer must be able to
change its target.
:::

:::readable MojoGrimoire.Parse.turnFunction MojoGrimoire.Parse.turnCall MojoGrimoire.Parse.bindTurn
*Rule: `rotate_bits_left[k](x)`.* The count $`k` of a turn of bits stands in
brackets, with or without its name `shift`, and is a whole number. The call
binds its argument $`x` as any other call does.
:::

:::readable MojoGrimoire.Parse.ownIterable? MojoGrimoire.Parse.iteratedPlace MojoGrimoire.Parse.askedMethod?
*Rule: `next(it)` and `iter(r)`.* When the operand is a struct of the program that
conforms to `Iterator`, `next(it)` is the call `it.__next__()`, whose value it moves once more. The operand must be
a place that may change. When it conforms to `Iterable`, `iter(r)` is
`r.__iter__()`, also of a type parameter with that bound. A type parameter whose bounds include neither trait of a loop has none of
these methods.
:::

:::readable MojoGrimoire.Parse.reversedBraces? MojoGrimoire.Parse.bracketedIterator?
*Rule: `reversed({…})`, and brackets.* Elements in braces are no set for `reversed` but a sequence, so one that stands there twice is given twice.
`reversed[T](xs)` is `reversed(xs)` when `xs` is a list or an array of elements of the type `T`, such elements in braces, or a
dictionary with such keys. A literal `[…]` of them may be a list or an array, which is `ambiguousCall`, and any other argument is `noMatchingInit`.
`enumerate`, `zip` and the other iterator functions have no parameters in brackets: `map[f](xs)` is `noMatchingInit`.
:::

```pins
MojoGrimoire.Parse.staticGetter 17627782405605117534

MojoGrimoire.Parse.bindBinary 9604208281668610169

MojoGrimoire.Parse.bindExpr 14243361061421405993

MojoGrimoire.Parse.bindPlace 284472651994265171

MojoGrimoire.Parse.bindCalled 4877276976576299761

MojoGrimoire.Parse.bindList 106387392243689538

MojoGrimoire.Parse.bindCalls 15127499116379909475

MojoGrimoire.Parse.bindsIndex 7989490347005198210

MojoGrimoire.Parse.bindSort 11739208403584474822

MojoGrimoire.Parse.bracketsOf 9724442990000781282

MojoGrimoire.Parse.turnFunction 17238745734769611230

MojoGrimoire.Parse.turnCall 16316931514190888672

MojoGrimoire.Parse.bindTurn 17708959770519871421

MojoGrimoire.Parse.bindGiven 2813329681602054348

MojoGrimoire.Parse.bindMade 17518136878457352333

MojoGrimoire.Parse.ownIterable? 1565399966359110655

MojoGrimoire.Parse.iteratedPlace 9653897829747375087

MojoGrimoire.Parse.askedMethod? 17771551766514498807

MojoGrimoire.Parse.calledField 7421387775655761971

MojoGrimoire.Parse.reversedBraces? 4189059839533715164

MojoGrimoire.Parse.bracketedIterator? 13389440399789872374
MojoGrimoire.Parse.bindPrefetch 15377882233093800185
```
