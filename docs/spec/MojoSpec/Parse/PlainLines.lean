import VersoManual
import MojoGrimoire.Parse.PlainLines
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Lines that mean nothing: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.decoratorsBeforePass
*Rule: decorators before `pass`.* The decorators before a `pass` or a `...` mean nothing, and
nothing in them is an error but their syntax.
:::

:::readable MojoGrimoire.Parse.endsConstant MojoGrimoire.Parse.separable MojoGrimoire.Parse.PlainLine MojoGrimoire.Parse.PlainLine.step MojoGrimoire.Parse.plainLines
*Rule: docstrings, separators and `async`.* One string after the value of a constant, on its
line or alone on the next, is the docstring of that constant. In

```
comptime N = 1 "how many"
```

`N` is 1. When the value is itself a string, a string after it is a part of the value. A field on
the line of its struct may have a docstring on the next line too.

At file scope a `;` separates imports, constants and `pass` as the end of a line does, and no
other declaration follows one.

An `async def` that nothing names is checked as the same function without `async`. What a call of
one gives is outside the subset.
:::

:::readable MojoGrimoire.Parse.lexAll MojoGrimoire.Parse.lex
*Definition: the tokens of a file.* The tokens of a file are the layout of its
lines, without those that mean nothing and without the decorators before imports. The first error in the
characters or in such a decorator is kept with them, and a file that has none is the sequence of its
tokens. The forms of inline MLIR stand there as calls.
:::

```pins
MojoGrimoire.Parse.decoratorsBeforePass 14084081691147538127

MojoGrimoire.Parse.endsConstant 11091897869492378398

MojoGrimoire.Parse.separable 11864838254992108409

MojoGrimoire.Parse.PlainLine 13836352202880755400

MojoGrimoire.Parse.PlainLine.step 10350513978464561641

MojoGrimoire.Parse.plainLines 9852311139361260346

MojoGrimoire.Parse.lexAll 4058945323448416967

MojoGrimoire.Parse.lex 7842317872575579965
```
