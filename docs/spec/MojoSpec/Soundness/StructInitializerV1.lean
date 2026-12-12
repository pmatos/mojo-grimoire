import VersoManual
import MojoGrimoire.Soundness.StructInitializerV1
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Building a struct with an explicit initializer" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.eligible MojoGrimoire.Soundness.StructFunctions.v1.body
An explicit initializer begins with `out self` of the enclosing struct type. Its remaining parameters are scalars or read-only structs. The body may assign a field of the receiver or a mutable scalar parameter, branch, loop and return. A return may be bare or construct the same struct again, as in `return Box(self.count + 1)`. The same rules apply to the rest of the block even after a return.

A receiver with fields starts empty. A write to a scalar parameter preserves this fact. A field write ends the guarantee of emptiness. Both arms of a conditional inherit the guarantee at entry, but it no longer holds at their join. A loop carries no such guarantee into its body or beyond it.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.atom MojoGrimoire.Soundness.StructFunctions.v1.target MojoGrimoire.Soundness.StructFunctions.v1.source
A field path starts at `self` and follows one or more declared fields. A scalar assignment can use a literal, a scalar parameter or a receiver field of the target type. With ordinary parameter names it may also use a scalar expression. While the receiver is known to be empty, a struct field may be built by fieldwise initialization from literals and scalar parameters. Their number and types must match the fields in declaration order.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.places MojoGrimoire.Soundness.StructFunctions.v1.ordinaryNames MojoGrimoire.Soundness.StructFunctions.v1.scalar MojoGrimoire.Soundness.StructFunctions.v1.actuals
For example, the expression `self.count + right.n` reads one initialized field of the receiver and one field of a borrowed parameter. Scalar expressions can combine such reads with literals, scalar variables, operators and ordinary function calls. A call or recursive return can take scalar expressions and borrowed structs. The parameters after the receiver must have ordinary source names for recursive construction.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.borrow MojoGrimoire.Soundness.StructFunctions.v1.forwarded MojoGrimoire.Soundness.StructFunctions.v1.forwarding MojoGrimoire.Soundness.StructFunctions.v1.mutableArgs
A function can pass on a read-only struct parameter or a struct field of that parameter. In an initializer, the borrow cannot start at `self`. Each forwarded argument requires a read-only struct parameter at its position. A field cannot serve as a mutable argument in the initializer body.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.borrow_eq MojoGrimoire.Soundness.StructFunctions.v1.forwarded_eq MojoGrimoire.Soundness.StructFunctions.v1.forwarding_eq MojoGrimoire.Soundness.StructFunctions.v1.scalar_eq MojoGrimoire.Soundness.StructFunctions.v1.actuals_eq MojoGrimoire.Soundness.StructFunctions.v1.target_eq MojoGrimoire.Soundness.StructFunctions.v1.source_eq
The public and shared rules agree on struct borrows and their positions, scalar expressions and arguments, receiver field paths and assignment sources.
:::

:::readable MojoGrimoire.Soundness.StructFunctions.v1.body_ops MojoGrimoire.Soundness.StructFunctions.v1.eligible_ops
Every body admitted here satisfies the shared rules for initializer bodies. Consequently each explicit initializer in this grammar also satisfies the shared initializer rules.
:::

```pins
MojoGrimoire.Soundness.StructFunctions.v1.eligible 3161845516227374312

MojoGrimoire.Soundness.StructFunctions.v1.body 14650415338300275091

MojoGrimoire.Soundness.StructFunctions.v1.atom 15353325184824903583

MojoGrimoire.Soundness.StructFunctions.v1.target 17852633685074886727

MojoGrimoire.Soundness.StructFunctions.v1.source 13187351247373208626

MojoGrimoire.Soundness.StructFunctions.v1.places 17566799890366274738

MojoGrimoire.Soundness.StructFunctions.v1.ordinaryNames 16222540173283709121

MojoGrimoire.Soundness.StructFunctions.v1.scalar 5288579343646528637

MojoGrimoire.Soundness.StructFunctions.v1.actuals 16005730884626541230

MojoGrimoire.Soundness.StructFunctions.v1.borrow 16402016376611890211

MojoGrimoire.Soundness.StructFunctions.v1.forwarded 7139208465614919647

MojoGrimoire.Soundness.StructFunctions.v1.forwarding 13381041925982489050

MojoGrimoire.Soundness.StructFunctions.v1.mutableArgs 6482714139104640654

MojoGrimoire.Soundness.StructFunctions.v1.borrow_eq 8964189338330330803

MojoGrimoire.Soundness.StructFunctions.v1.forwarded_eq 15844545500178079256

MojoGrimoire.Soundness.StructFunctions.v1.forwarding_eq 14245506830615503763

MojoGrimoire.Soundness.StructFunctions.v1.scalar_eq 10597408136361922412

MojoGrimoire.Soundness.StructFunctions.v1.actuals_eq 1120383430036025004

MojoGrimoire.Soundness.StructFunctions.v1.target_eq 11837083552295896758

MojoGrimoire.Soundness.StructFunctions.v1.source_eq 9666801977141947962

MojoGrimoire.Soundness.StructFunctions.v1.body_ops 18033014335838882130

MojoGrimoire.Soundness.StructFunctions.v1.eligible_ops 4573333967233722212
```
