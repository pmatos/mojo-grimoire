import VersoManual
import MojoGrimoire.Parse.Implicit
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Implicit conversions" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.inferConverted
*Rule: where a value converts.* Where a value of a struct is expected and
stands in the text as a value of another type, it is converted when an
initializer allows it. That is the value of a variable with a type, of an
assignment and of a `return`, an argument, and an element of a list or a
tuple that has a type. The argument of a written construction `S(e)` converts
in the same way. One conversion never follows another, so with `S` made from
a `C`, and `C` from an `Int`, `var s: S = 1` is a `typeMismatch`. In the same
places a boolean scalar becomes a $`\mathsf{Bool}`. A value that can be written converts to
`Error`, but a literal of a list calls an initializer that `Error` does not have:
`var e: Error = [1]` is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.misfitBraces
*Rule: braces that do not fit a parameter.* An argument in braces that makes no value of the type of
its parameter is a `typeMismatch`, where the same braces for a variable are `noMatchingInit`. It is `noMatchingInit`
too when an `@implicit` initializer of that type takes the set or the dictionary that the braces are by themselves, or a number that several values in
the braces make. An
`Optional` and an `Error` can be made of any value, so there it is `noMatchingInit` for an argument too,
but a dictionary for an `Optional` that holds another type, `{1: 2}` for an `Optional[Int]`, is a `typeMismatch`.
:::

:::readable MojoGrimoire.Parse.TyEnv.inferPassed
*Rule: converted arguments.* The new value that a conversion makes is
borrowed or owned by the parameter that takes it. A `mut` parameter takes
none, so a variable of the type `StaticString` is no argument for `mut x: String`, nor for `ref x: String`. A `ref` parameter takes one only when it is made from a value passed in
registers (`TyEnv.inMemory`), such as a literal or the `Int` that a call
returns, and not from a place, a tuple or what a function that raises gives. A value that two
initializers would convert equally well is not converted. A member `.c` and
braces, `{x=1}` or `{1, 2}`, get their type from the parameter whatever its convention is, and a list literal gets it from the
parameter and its own elements (`leftToArgument`). Nothing converts to a view there but a string literal.
A literal of a list or a dictionary is an argument like any other for a parameter of the type `Error`,
which takes its text, unless the parameter is a reference: there it is `noMatchingInit`.
:::

:::readable MojoGrimoire.Parse.fitsParam MojoGrimoire.Parse.operandFor
*Rule: converted operands.* The operand of an operator on a struct is the
argument of its method, and converts as one: to an optional value that holds
it, by an initializer of the parameter's type, or as a literal of that type. In `a + 2` the method of `a`
takes `2`. In `1 == a` the comparison is that of `a` with `1`, so `1`
converts, while in `2 + a` nothing does.
:::

:::readable MojoGrimoire.Parse.clashingFunctions MojoGrimoire.Parse.mergedValues
*Rule: elements that convert to another.* In a list literal of which no type
is expected, an element whose type the others convert to gives the list its
type: `[C(1), 2]` is a list of `C`. Numbers of lanes have their own rule.
Two functions whose parameters have different
names have no type in common, although each would fit where the other is expected, and
neither do an instance `g[Int]` and another function. As the first two elements they are a
`typeMismatch`, unless a type is expected of them. When the first two agree, their type
is that of any function value, so `[f, f, g]` is a list.
:::

```pins
MojoGrimoire.Parse.misfitBraces 15689556989925235566

MojoGrimoire.Parse.inferConverted 6227356258672163071

MojoGrimoire.Parse.TyEnv.inferPassed 16166322190617948844

MojoGrimoire.Parse.fitsParam 12792659099893244828

MojoGrimoire.Parse.operandFor 11492207104917024389

MojoGrimoire.Parse.mergedValues 17396170971648810818

MojoGrimoire.Parse.clashingFunctions 13480433804285173810
```
