import VersoManual
import MojoGrimoire.Parse.DictValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Dictionary and set literals" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.TyEnv.fitAll MojoGrimoire.Parse.dictLiteral
*Rule: the type of a dictionary literal.* Where a type of dictionaries is
expected, each key and each value takes its type from it, and the literal its hasher. Where none is
expected, or a type parameter is, the first pair alone gives the types, each as a variable declared
with that value has. A tuple among them keeps the type it has by itself: `(1, 2)`
is no `Tuple[Float64, Int]`. A list literal has as many elements as an array type says. A key or a value that does not fit, a type that
cannot be that of a key, and one that cannot be copied leave the literal
without a type, which is `noMatchingInit`. Where a struct is expected that has no
initializer, the literal is the call of it with an argument missing, `arityMismatch`. The literal is a
`Dict`, which does not convert to a `StringDict`: `typeMismatch`.

Where no type is expected, views among the keys all have the type that names what any of them shows, and so do
those among the values. So `{a.strip(): 1, b.strip(): 2}` holds views of `a` and of `b`, and ends when
either changes.
:::

:::readable MojoGrimoire.Parse.tableBuilders MojoGrimoire.Parse.setValue MojoGrimoire.Parse.listLiteral MojoGrimoire.Parse.setCreation MojoGrimoire.Parse.setOfType?
*Rule: making a set.* A set is made of values of the type of its elements,
which must be copied. `Set[T](xs)` of one list holds the elements of
$`xs`, and of other arguments those arguments. A list literal is a list here, but an array
is one element: `Set(a)` of an array $`a` holds $`a`. With none it is empty. A literal has the hasher
that the expected type names.
:::

:::readable MojoGrimoire.Parse.openCreation?
*Rule: one value in braces for a struct.* Where a struct is expected whose `@implicit`
initializer has parameters in brackets, `{e}` is what `e` converts to.
:::

:::readable MojoGrimoire.Parse.sizedBraces?
*Rule: a size in braces.* Where a dictionary or a deque is expected, `{capacity = n}` is a
value with room for $`n` elements.
:::

:::readable MojoGrimoire.Parse.setOf? MojoGrimoire.Parse.mixedNumbers MojoGrimoire.Parse.initParams? MojoGrimoire.Parse.setLiteral MojoGrimoire.Parse.dictOfCall MojoGrimoire.Parse.bracesValue
*Rule: the type of a set literal.* Where a type of sets is expected, each
element takes its type from it, and the literal its hasher. Where a struct of the program is expected,
or a number, the braces are a call of that type, which may leave out the arguments that have a default value.
Values that do not fit the parameters of the initializer are `noMatchingInit`.
Where a tuple is expected, they hold its elements. For an `Optional`, `{}` is the empty one, and `{x}` holds $`x`, which must have
the type itself. Where no type is expected,
the elements take one type together, as those of a list literal do, and views the origins of all of them.
Literals of integers and of other numbers do not, and neither do tuples of
different types, which is a `typeMismatch`.
Elements that cannot be keys, or that cannot be copied, are
`noMatchingInit`. `{}` is an empty dictionary, list or view where one is expected, and has
no type where none is, as `[]` has none. `{length = n}` is a `Layout` where one
is expected, and braces with names, such as `{x = 1}`, are a call of the expected type. Where a pointer is expected, `{to = x}` and `{unsafe_from_address = n}` call its type
with the same arguments, and names that fit no initializer are `noMatchingInit`. `Set(…)` takes the type of its
elements from its arguments. A range and an iterator are no such argument, so `Set(range(3))` is `noMatchingInit`.
A constant that is a dictionary is a dictionary
literal of the constant's type (`dictOfCall`).
:::

:::readable MojoGrimoire.Parse.containsCall
*Rule: `in`.* `a in b` is the call `b.__contains__(a)` with $`a` evaluated
first, and it has the type that the method returns. $`a` becomes a value of the
type of the parameter, unless that is a tuple. In a list, an array, a view, a deque, a linked
list or a tuple it is a search among the elements, which must be comparable, and so must $`a`:
`typeMismatch` otherwise, before the constraint is one. A tuple with no element of the type of $`a` is a `violatedConstraint`. The types of the elements are
compared with that of $`a` from the first on, and a type parameter met before they agree is an `unprovenConstraint`. In a tuple a view is sought among the views of
the same elements, whatever they show. In a
string or a view of one it looks for a part equal to $`a`. A method named without a call, `v.m in s`, is no text (`typeMismatch`). A quoted literal $`a` takes the type of the
parameter of `__contains__`, such as `StaticString`. A number holds only itself.
Anything else is `missingMethod`, but the name of a type whose values can be searched, as in
`1 in List[Int]`, is `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.appliedCreation
*Rule: what a construction expects.* The arguments of $`T(e_1, \ldots, e_n)` are
expected to have the types of the elements when $`T` is a type of tuples, the
type of what is held when it is an `Optional`, and the types of the
initializer's parameters when it is a type of dictionaries. The arguments of an owner of
memory may have names (`ownerOf?`).
:::

:::readable MojoGrimoire.Parse.untypedSought?
*Rule: seeking what has no type.* In `.c in s` for a text `s`, a view of any origin is expected, so
the type of `.c` stays open, `arityMismatch`. Braces with names are no number and no text, `typeMismatch`.
:::

```pins
MojoGrimoire.Parse.TyEnv.fitAll 17346400832545409781

MojoGrimoire.Parse.dictLiteral 17588119866589070219

MojoGrimoire.Parse.appliedCreation 4967108019077146262

MojoGrimoire.Parse.bracesValue 5114126037818471107

MojoGrimoire.Parse.tableBuilders 10865218857645076737

MojoGrimoire.Parse.setValue 11590070409377266606

MojoGrimoire.Parse.setCreation 10766276634088462651

MojoGrimoire.Parse.setOfType? 12611222406642129392

MojoGrimoire.Parse.setOf? 8065789072041570328

MojoGrimoire.Parse.mixedNumbers 8010872974605958292

MojoGrimoire.Parse.initParams? 9132498068821464384

MojoGrimoire.Parse.setLiteral 10520126287344353263

MojoGrimoire.Parse.openCreation? 17840241697684239527

MojoGrimoire.Parse.containsCall 1251432706554416372

MojoGrimoire.Parse.listLiteral 11428585960388642433

MojoGrimoire.Parse.sizedBraces? 17669241847726559825

MojoGrimoire.Parse.dictOfCall 3400885536291340482

MojoGrimoire.Parse.untypedSought? 10406929566896249555
```
