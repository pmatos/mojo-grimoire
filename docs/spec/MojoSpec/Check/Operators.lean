import VersoManual
import MojoGrimoire.Check.Operators
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Operators`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Operators: readable blocks" =>

:::moduleDocs (fingerprint := "543319404782829209")
:::

The types and constant values of operators, which the checker gives the
operands of a unary or a binary operator, and the indices that Mojo
computes when it compiles the program. The type of a binary operator's
result, whatever its operands, is also what inference gives it, but for
`and` and `or` on two operands of the same type that they give
(`testedSame`, #187). A `Bool`
compared with an empty literal is a type mismatch, found from the forms
of the operands before they are read (#286). An operator method declared
with another number of operands than its operator takes is rejected where
the compiler resolves its signature (`operatorMisfit`).

:::readable MojoGrimoire.Check.compares (fingerprint := "4667244952484152006")
*Definition: comparisons.* $`<`, $`\le`, $`>`, $`\ge`, $`==` and $`!=`
compare.
:::

:::readable MojoGrimoire.Check.boolLiteralMisfit (fingerprint := "7438339560901310622")
*Rule: a $`\mathsf{Bool}` compared with an empty literal.* When the left
operand of $`<`, $`\le`, $`>`, $`\ge`, $`==` or $`!=` is a
$`\mathsf{Bool}` and the right one is an empty literal with no type,
the literal is the argument `rhs` of the $`\mathsf{Bool}`'s method,
which the compiler cannot convert to a $`\mathsf{Bool}`: a type
mismatch, found from the operands' forms before they are read (#286).
A literal with typed elements is one too when its first element is an
$`\mathsf{Int}`, a list, an array, a struct or `None` (`boolRhsMisfit`, #338); the
others wait for #165, one made only of empty literals for #300, and an
empty literal on the left has no type at all.
:::

:::readable MojoGrimoire.Check.binaryResult (fingerprint := "7037857992261783058")
*Definition: the result of an operator.* An arithmetic operator gives an
$`\mathsf{Int}`, and every other binary operator a $`\mathsf{Bool}`,
whatever its operands: inference types an expression by it, but for
$`\mathsf{and}` and $`\mathsf{or}` on two operands of the same tested type.
:::

:::readable MojoGrimoire.Check.testedSame MojoGrimoire.Check.builtinTested MojoGrimoire.Check.testable (fingerprint := "7631209673898430910")
*Definition: tested operands.* $`\mathsf{and}` and $`\mathsf{or}` on two
operands of the same type give the operand that decides, of that type,
when it is a struct (#191), an $`\mathsf{Int}` or a list (#187). The model
gives the $`\texttt{\_\_bool\_\_}` of an $`\mathsf{Int}` and of a list, which
$`\mathsf{not}` and $`\mathsf{truth}` take beside a $`\mathsf{Bool}`.
:::

:::readable MojoGrimoire.Check.binaryTy MojoGrimoire.Check.unaryTy (fingerprint := "13102704010626684889")
*Rule: operators.* Arithmetic takes two $`\mathsf{Int}` and gives an
$`\mathsf{Int}`; $`<`, $`\le`, $`>`, $`\ge`, $`==` and $`!=`
take two values of the same type, $`\mathsf{Int}` or $`\mathsf{Bool}`,
and give a $`\mathsf{Bool}` (#185); $`\mathsf{and}` and $`\mathsf{or}` give
the type of two operands of the same tested type (`testedSame`), and
otherwise take and give $`\mathsf{Bool}`. Negation takes an
$`\mathsf{Int}`; $`\mathsf{not}` and $`\mathsf{truth}` take a
$`\mathsf{Bool}`, an $`\mathsf{Int}` or a list, and give a $`\mathsf{Bool}`
(`testable`, #187).
:::

:::readable MojoGrimoire.Check.operatorArity MojoGrimoire.Check.operatorMisfit (fingerprint := "1750165709599360378")
*Rule: the operands of an operator method.* An operator method that
inference calls takes as many operands, `self` among them, as its
operator: two for a binary, reflected or in-place operator, one for
`__neg__` and `__bool__`. One that takes another number is
`arityMismatch`, which the compiler reports as it resolves the
method's signature: where a body first looks the method up, by an
operator or by a call of it by name, or else once the bodies are
checked (#231).
:::

:::readable MojoGrimoire.Check.constInt (fingerprint := "9756288911309015926")
*Definition: constant indices.* An index made only of integer literals,
negation, $`+`, $`-`, $`\times`, `//` and `%` has a value that Mojo
computes when it compiles the program, with the same integer arithmetic
as a run.
:::
