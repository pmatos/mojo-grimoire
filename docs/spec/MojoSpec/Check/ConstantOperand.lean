import VersoManual
import MojoGrimoire.Check.ConstantOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.ConstantOperand` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Constant operands: readable blocks" =>

:::moduleDocs
:::

Mojo computes some expressions while it compiles the program. Their values
are constants: they stand in no memory, so there is nothing that $`e\,\hat{}`
could move, and `(1 + 2)^` is $`\mathsf{transferFromConstant}`. An expression
that calls a function gives a value of its own, and its transfer is that
value: `(Int(7) // 2)^` is 3.

:::readable MojoGrimoire.Check.ConstantKind MojoGrimoire.Check.ConstantKind.type? MojoGrimoire.Check.numbersConstant MojoGrimoire.Check.convertedKind MojoGrimoire.Check.constantKind MojoGrimoire.Check.constantOperand
*Definition: constants.* An expression is a constant when it is one of
these:

* a literal, or $`\mathsf{None}`;
* $`T(e)` for a number type $`T` and an integer constant $`e`, such as
  `UInt8(3)`, or a constant $`e` that has the type $`T` already, such as
  `UInt8(UInt8(3))`. `Int(UInt8(3))` is a call, and so is the conversion of a
  floating-point literal or of a truth value;
* a unary operator on a constant number or truth value;
* a comparison or an arithmetic operator on two of them. The operators `//`,
  `%` and `**` are calls when an operand is a converted number, and so is
  `**` when one is a floating-point literal;
* $`a + b` for two constant texts. Any other operator on a text is a call.

`and` and `or` never give a constant, since they choose one of their operands
when the program runs.
:::

:::readable MojoGrimoire.Check.constantIndex MojoGrimoire.Check.withIndexNumbers MojoGrimoire.Check.listWithIndexNumbers MojoGrimoire.Check.holdsFolded
*Definition: constants of inline MLIR.* An index of `__mlir_type.index` that is a constant where it is written is
one of these constants too: that of a constant number of any integer type, or an operation that is a constant.
So is the `Int` of it, `Int(mlir_value=i)`, by any name of `Int`. An array takes no
operation on such indices in its subscript: that is $`\mathsf{valueAsType}`.
:::

:::readable MojoGrimoire.Check.constantPlace
*Definition: the location of a constant.* A transfer names a location. That
of a constant is no memory of the program, which the transfer rejects, and so is
that of a member of a constant.
:::

```pins
MojoGrimoire.Check.withIndexNumbers 16979421907112020000

MojoGrimoire.Check.listWithIndexNumbers 16011131707479776654

MojoGrimoire.Check.ConstantKind 18424642790131394642

MojoGrimoire.Check.numbersConstant 13561487491880609485

MojoGrimoire.Check.constantKind 5072360334062942185

MojoGrimoire.Check.constantOperand 8487738779920915967

MojoGrimoire.Check.constantPlace 17691915680827693117

MojoGrimoire.Check.ConstantKind.type? 1966216727770034202

MojoGrimoire.Check.convertedKind 17143693966690981236

MojoGrimoire.Check.constantIndex 3707256468610490090

MojoGrimoire.Check.holdsFolded 700715781367501319
```
