import VersoManual
import MojoGrimoire.Comptime.FunctionTraits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Function types as traits: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.thinText MojoGrimoire.Comptime.traitType? MojoGrimoire.Comptime.traitMarkers MojoGrimoire.Comptime.traitParam MojoGrimoire.Comptime.traitOf
*Definition: the trait of a function type.* `def(Int) -> Int`, without `thin`, is
a trait. It promises the call that the type describes, and that its values can be
moved and destroyed. `F: def() & Copyable` asks for a copy too. A function type
itself, `f[def() thin](g)`, does not have the trait.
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

:::readable MojoGrimoire.Comptime.calledAs? MojoGrimoire.Comptime.asBound MojoGrimoire.Comptime.calledPrefix MojoGrimoire.Comptime.calledBy MojoGrimoire.Comptime.calledEntries MojoGrimoire.Comptime.calledNames MojoGrimoire.Comptime.declarationsOf MojoGrimoire.Comptime.calledKey MojoGrimoire.Comptime.noteCalled MojoGrimoire.Comptime.calledAt? MojoGrimoire.Comptime.Scope.callsByBound MojoGrimoire.Comptime.filledArgs? MojoGrimoire.Comptime.ownArgs
*Rule: calls through a bound.* Where the type of `f` is a parameter
`F: def(a: Int, b: Int = 3) -> Int`, a call of `f` follows that text, and not the
declaration of the function given for it. The call may raise what the text says, also
where the function raises nothing. `f(b=2, a=1)` passes 1 for the first
parameter of that function, whatever its name, and `f(1)` passes 3 for the
second, even where the function has another default value or none.
Where the text gives a value and the function a reference, the call gives a copy.

The parameter is the one that the declaration writes. With `f: F` and `g: G`, whose texts differ, each call follows
its own text, also in an instance where `F` and `G` are the type of one closure, and also through a variable or a field of that type,
and through the result of a call, `pick(g)(y=1)`. Two variables with one name in different blocks are two: each follows the text of the value that
its own declaration gives.
:::

:::readable MojoGrimoire.Comptime.writtenArgs? MojoGrimoire.Comptime.argumentsFor? MojoGrimoire.Comptime.typedArgs
*Rule: calls through a declared type.* A constant or a parameter in brackets that is declared with a function type, `comptime f: def(y: Int, x: Int = 1) thin -> Int = k`, is
called by the names, the markers and the default values of this type, whatever those of `k` are. The arguments run
in the order in which the call writes them: `f(x=a(), y=b())` runs `a` first.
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

MojoGrimoire.Comptime.fits 2177421993773888286

MojoGrimoire.Comptime.callTypes 4733091899004550059

MojoGrimoire.Comptime.meets 672626612446314794

MojoGrimoire.Comptime.traitMarkers 15485539373256033940

MojoGrimoire.Comptime.callParams 13168897727438395522

MojoGrimoire.Comptime.calledAs? 10220695855270751978

MojoGrimoire.Comptime.asBound 1737698281369123983

MojoGrimoire.Comptime.calledPrefix 9377487113368037994

MojoGrimoire.Comptime.calledNames 15276442990407400766

MojoGrimoire.Comptime.Scope.callsByBound 12188827149027972283

MojoGrimoire.Comptime.ownArgs 17948968851748998677

MojoGrimoire.Comptime.traitParam 13309020182023050972

MojoGrimoire.Comptime.calledBy 12726134007503943549

MojoGrimoire.Comptime.calledEntries 18195081822978674910

MojoGrimoire.Comptime.calledKey 425497063516012862

MojoGrimoire.Comptime.noteCalled 14444927542401472115

MojoGrimoire.Comptime.calledAt? 14151798180341697609

MojoGrimoire.Comptime.declarationsOf 16094234828819414550

MojoGrimoire.Comptime.argumentsFor? 17013060516496645075

MojoGrimoire.Comptime.typedArgs 7838056330664780459

MojoGrimoire.Comptime.filledArgs? 6088043101795258259

MojoGrimoire.Comptime.writtenArgs? 2655981910658821531
```
