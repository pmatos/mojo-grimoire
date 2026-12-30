import VersoManual
import MojoGrimoire.Comptime.FunctionTraits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function types as traits: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.thinText MojoGrimoire.Comptime.traitType? MojoGrimoire.Comptime.traitMarkers MojoGrimoire.Comptime.traitParam MojoGrimoire.Comptime.traitOf MojoGrimoire.Comptime.readTrait
*Definition: the trait of a function type.* `def(Int) -> Int`, without `thin`, is
a trait. It promises the call that the type describes, and that its values can be
moved and destroyed. `F: def() & Copyable` asks for a copy too. A function type
itself, `f[def() thin](g)`, does not have the trait.
:::

:::readable MojoGrimoire.Comptime.rejectUndeclaredIn
*Rule: names in such a type.* The trait `def(A) -> B` is no type, so `Box[def(A) -> B]` is
`typeMismatch` where `Box` takes one. A name in it that nothing declares comes first, `unknownVariable`.
:::

:::readable MojoGrimoire.Comptime.callParams MojoGrimoire.Comptime.fits MojoGrimoire.Comptime.callTypes MojoGrimoire.Comptime.meets
*Rule: what has such a trait.* A closure, a plain function given by its name and
a struct that declares the trait have it when they take as many arguments, of
the same types, and give the same type. The type is what counts, not how it is
written, for `Tuple[Int, Bool]` and `StaticString` as for `Int`. A function that does not raise fits where
the trait says `raises`, and none that raises fits where it does not. The type of
the errors must be the same: none converts to another, and a function declared
`raises Never` fits only `raises Never`. A parameter
that is only read fits one that the trait passes by `var`, `mut` or `ref`. No other convention fits a different
one: a function with a `ref` parameter meets only a trait with `ref` there. The names of
parameters matter only where one of the two takes an argument by its name alone.
A function that returns a reference fits a trait whose result is one into as many places or more, and one whose
result is the value. For the former, the parameters that its reference points into are passed in the same way in
both, or are `ref` in the trait and only read in the function. `*xs` always has the same convention in both.
As a type argument, the type of one function or of `None` fits where the bounds ask only that
values can be moved, copied and destroyed.
:::

:::readable MojoGrimoire.Comptime.calledAs? MojoGrimoire.Comptime.asBound MojoGrimoire.Comptime.calledPrefix MojoGrimoire.Comptime.calledNames MojoGrimoire.Comptime.Scope.callsByBound MojoGrimoire.Comptime.ownArgs
*Rule: calls through a bound.* Where the type of `f` is a parameter
`F: def(a: Int, b: Int = 3) -> Int`, a call of `f` follows that text, and not the
declaration of the function given for it. The call may raise what the text says, also
where the function raises nothing. `f(b=2, a=1)` passes 1 for the first
parameter of that function, whatever its name, and `f(1)` passes 3 for the
second, even where the function has another default value or none.
Where the text gives a value and the function a reference, the call gives a copy.
:::

:::readable MojoGrimoire.Comptime.bodyNames
*Definition: the names in a body.* The body of a function sees its arguments, and behind them
the names in scope where it is declared. In the call of a closure, `self` is the receiver of the
method around it.
:::

```pins
MojoGrimoire.Comptime.bodyNames 16964592694057375469

MojoGrimoire.Comptime.thinText 6169799324351638182

MojoGrimoire.Comptime.traitType? 10406916454954086934

MojoGrimoire.Comptime.traitOf 5096191825968847989

MojoGrimoire.Comptime.readTrait 1394838552975469055

MojoGrimoire.Comptime.fits 2177421993773888286

MojoGrimoire.Comptime.callTypes 4733091899004550059

MojoGrimoire.Comptime.meets 8888379841666415199

MojoGrimoire.Comptime.traitMarkers 15485539373256033940

MojoGrimoire.Comptime.callParams 13168897727438395522

MojoGrimoire.Comptime.calledAs? 10220695855270751978

MojoGrimoire.Comptime.asBound 1737698281369123983

MojoGrimoire.Comptime.calledPrefix 9377487113368037994

MojoGrimoire.Comptime.calledNames 3531964384330283691

MojoGrimoire.Comptime.Scope.callsByBound 12188827149027972283

MojoGrimoire.Comptime.ownArgs 18239551223877081781

MojoGrimoire.Comptime.traitParam 13309020182023050972

MojoGrimoire.Comptime.rejectUndeclaredIn 17529265718802606385
```
