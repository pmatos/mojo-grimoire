import VersoManual
import MojoGrimoire.Check.CallArms
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.CallArms`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Calls of the standard library and methods: readable blocks" =>

:::moduleDocs
:::

Two forms of call are checked with the checks of their arguments given:
a call of a name that the program does not declare, which may be one of
the standard library's, and a method call.

:::readable MojoGrimoire.Check.builtinCall MojoGrimoire.Check.lacksBrackets MojoGrimoire.Check.endsBroken
*Rule: a call of an undeclared name.* The error that a handler catches
has the type `Error`. `Error(e)` and `raise` check their message as `print`
checks its arguments; a bare `raise` needs a current error. A type of error
without a handler is `unhandledError`, two types without a common one are
`noCommonError`, and an error that does not convert to what the function raises
is a `typeMismatch`.
A generic type of the library called with nothing, such as `Dict()`, is
`noMatchingInit`, also where a variable, a parameter or a result has the full type;
and so is `DictKeyError(3)`. `List(e)` is so too when $`e` gives no elements, once the
errors of $`e` itself are reported: `List(map[f](xs))` has the error of `map`. A type that needs an import, such as `Set`, has no
name without it, and the call is an `unknownVariable`.
A `*e` that the call cannot take is an error once the arguments are typed.
A library call of `range` gives the range type determined by its
arguments (`checkRange`). The functions `iter` and `next` on a range
follow the rules of `checkIteration`. A `for` loop copies the range.
Testing and advancing both read the cursor. The test gives `Bool`, and
advancing gives the element type (`checkCursor`).
A variable that a call that never returns finds with a part moved out is
`partiallyDestroyed`.
A call of an overloaded name that no declaration fits is
`noMatchingInit`, or `noMatchingMethod` for $`p.m(e^*)`, and one that
two declarations fit equally well is `ambiguousCall`, and one whose
arguments do not bind to the parameters of its only declaration is
`arityMismatch` or `unexpectedKeyword`, each once its arguments
are typed, so that an argument's own error comes first.
The index of a vector of several lanes is an error at instantiation (`vectorIndexError`).
In an expression, `var x` and `ref x` declare nothing and are `invalidType`.
Any other undeclared name may be a method of a string, and is otherwise
`unknownVariable`.
:::

:::readable MojoGrimoire.Check.searchedElem? MojoGrimoire.Check.searchMisfit
*Rule: a search among values without equality.* `xs.count(x)`, `xs.index(x)` and `x in xs` compare
`x` with the elements of a list, an array, a deque or a linked list. When these have no equality,
the call is an error: a `typeMismatch` when `x` has another type than they have, and otherwise that of the
constraint, which is violated, or unproven for the type of a type parameter.
:::

:::readable MojoGrimoire.Check.layoutError?
*Rule: the size of what is no type.* `size_of[T]()` and `align_of[T]()` are `noMatchingInit` when $`T` is a number or a
trait, or a type that leaves out an origin: `size_of[V]()`, `size_of[V[_]]()` and `size_of[StringSpan]()`. One inside the
brackets of another type, `size_of[List[V]]()`, is a `typeMismatch` as anywhere.
:::

:::readable MojoGrimoire.Check.checkMethodCall
*Rule: a method call.* The indices of the receiver are checked first.
$`p.\mathsf{\_\_init\_\_}(e)` on a list $`p` makes a new list from $`e`;
with no argument it is an empty list, and with more than one it is
`noMatchingMethod` once its arguments are typed. A search comes next (`searchMisfit`). A method call
$`p.m(e^*)` resolves its arguments (`resolveMethodArgs`) and takes its
signature from `calledMethodSig`: when the receiver's type has no method
$`m` but a field $`m`, it is a call of that field, rejected once its
arguments are typed. A receiver that is the whole value a call returns,
which no reference gives, is held for the method's `self` (`methodCall`).
The values in brackets of a call on an `Atomic` must fit it (`checkOptions`).
The origins of its arguments take the place of the parameters that its result
type names (`settledSig`).
:::

```pins
MojoGrimoire.Check.checkMethodCall 16017539599771862514

MojoGrimoire.Check.layoutError? 2843684867421469906

MojoGrimoire.Check.builtinCall 17586243476971358477

MojoGrimoire.Check.endsBroken 316704749769568211

MojoGrimoire.Check.searchedElem? 14437669522023951565

MojoGrimoire.Check.searchMisfit 6227107148602357603

MojoGrimoire.Check.lacksBrackets 17296292341820936647
```
