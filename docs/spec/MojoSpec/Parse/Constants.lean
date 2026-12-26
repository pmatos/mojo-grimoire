import VersoManual
import MojoGrimoire.Parse.Constants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of parameters and constants: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.twoStars MojoGrimoire.Parse.ctParams MojoGrimoire.Parse.boundName MojoGrimoire.Parse.paramBound MojoGrimoire.Parse.markInferred MojoGrimoire.Parse.plainTypeParams? MojoGrimoire.Parse.ctClaims MojoGrimoire.Parse.addSignature
*Definition: parameters in brackets.*
$$`\begin{array}{lcl}
\mathit{tparams} & ::= & [\,(\mathit{tparam}~,)^*~\mathit{tparam}^?\,] \\
\mathit{tparam} & ::= & *^?~x~(:~\mathit{bound})^?~(= \mathit{arg})^? \mid * \mid /\!/ \\
\mathit{bound} & ::= & K~(\&~K)^* \mid \mathit{type}
\end{array}`
No $`x` is `_`, `None` or `Self`. The parameters before `//` take their arguments only from the types of a
call's arguments and of the values of later parameters, and those after `*`, or after a parameter `*ns`, only by
name. So there is one `*` at most, and a parameter `*ns` has no default value.
`//` stands at most once, and after a parameter. Whether a single name after `:` is a trait or the type of a value
depends on its declaration. A bound `K` may also be a function type that is
not `thin`, as in `F: def(Int) -> Int & Copyable`. A declaration whose parameters are only types
with their bounds is a generic one, and the program keeps any other's
parameters with the claims after its `where`. There may be several, `where a
where b`, and all must hold. A claim may have a message for its error, a string
literal, as in `where (n > 0, "too small")`, or a text after it, `where c else "…"`.
The claims of a constant stand between its type and its `=`.
:::

:::readable MojoGrimoire.Parse.namesNoTrait
*Definition: a bound that joins other things than traits.* `A & B` as a bound is a composition of
traits when both may be traits. When one is the name of a type, a function or a constant
whose value is a literal, the bound is an expression with the operator `&`, which is an error of
that operator: `[T: Copyable & Int]` is `missingMethod`.
:::

:::readable MojoGrimoire.Parse.discardSubscript
*Rule: brackets after `_`.* `comptime _[a: Int] = e` declares nothing: `_` is no constant that can have
parameters, so `a` is no name in $`e`. An error of $`e` comes first, and without one the
declaration is a syntax error.
:::

:::readable MojoGrimoire.Parse.constValue MojoGrimoire.Parse.ConstPattern MojoGrimoire.Parse.constPatterns MojoGrimoire.Parse.constParts MojoGrimoire.Parse.constPattern MojoGrimoire.Parse.lineDocstring MojoGrimoire.Parse.constType MojoGrimoire.Parse.constDecl MojoGrimoire.Parse.ctConstant MojoGrimoire.Parse.ctAssert
*Definition: constants and claims.*
$$`\begin{array}{lcl}
\mathit{const} & ::= & \mathsf{comptime}~x~\mathit{tparams}^?~(:\mathit{type}~(\&~K)^*)^?~(\mathsf{where}~e)^*~(= (e \mid \mathit{type}))^? \\
& \mid & \mathsf{comptime}~\mathit{cpat}~(,~\mathit{cpat})^*~= (e \mid \mathit{type}) \\
\mathit{cpat} & ::= & x \mid \mathtt{\_} \mid (\mathit{cpat}~(,~\mathit{cpat})^*~,^?) \\
\mathit{claim} & ::= & \mathsf{comptime~assert}~e~(,~e)^?
\end{array}`
The $`\mathit{bound}` is that of a parameter: traits joined by `&`, or a type.
What reads as both a value and a type is a value. A constant without a value
is a member of a trait. If that member is a type, its bounds follow the `:`,
several joined by `&`, as in `comptime E: Copyable & Deinitable`. A constant with parameters may claim something of them with
`where`, as a function does. A constant in a block has a value.
Where the type is written, a member of it needs no name for the type:
`comptime L: InlineLevel = .never`, also in the arms of a conditional.
`comptime a, (b, _) = e` declares constants from the parts of one tuple, and `_`
declares none. A pattern in parentheses, or `_`, has no type and no parameters after
it, and cannot stand in a struct or a trait.
A string literal after a constant on its line is the constant's docstring, and so
is one alone on the line after a constant of the file, a struct or a trait. A
constant of the file that names an origin of the library, such as
`MutUntrackedOrigin`, is another name of that origin (`originConstants`).
:::

:::readable MojoGrimoire.Parse.bracketedType MojoGrimoire.Parse.handlerHead
*Definition: the head of a handler.* After `except` comes the name of a struct,
a type and `as` with a variable, or a variable alone, with or without `as`. So a
single name is a type only if a struct has it, and a type of another form needs
`as`. Parentheses may stand around a type and not around the variable. A generic type of the library needs no parameters there: no
error has such a type, so that handler takes none.
:::

:::readable MojoGrimoire.Parse.handlers
*Definition: the handlers of a `try`.* They follow one another at the column of
the `try`, and each is tried when those before it do not take the error.
:::

```pins
MojoGrimoire.Parse.ctParams 1683798067019079137

MojoGrimoire.Parse.paramBound 12869956692898168348

MojoGrimoire.Parse.markInferred 9555874257694227439

MojoGrimoire.Parse.plainTypeParams? 12091027679321870816

MojoGrimoire.Parse.ctClaims 14070582922303390594

MojoGrimoire.Parse.addSignature 6130417844818587582

MojoGrimoire.Parse.constValue 2755937416957426551

MojoGrimoire.Parse.constDecl 17109234022922140101

MojoGrimoire.Parse.ctConstant 6487628070731478316

MojoGrimoire.Parse.ctAssert 7821497056807620193

MojoGrimoire.Parse.handlerHead 15676983590536673082

MojoGrimoire.Parse.lineDocstring 6830251554830353584

MojoGrimoire.Parse.boundName 855300544683062555

MojoGrimoire.Parse.bracketedType 15833847410797050199

MojoGrimoire.Parse.handlers 9848611166754325890

MojoGrimoire.Parse.twoStars 6543026915955548496

MojoGrimoire.Parse.constType 6468045576978324897

MojoGrimoire.Parse.ConstPattern 8733826477108907775

MojoGrimoire.Parse.constPatterns 16184551394515538265

MojoGrimoire.Parse.constParts 14387815948141352046

MojoGrimoire.Parse.constPattern 3698693186609579741

MojoGrimoire.Parse.namesNoTrait 17634681122930743825

MojoGrimoire.Parse.discardSubscript 17780350595105485812
```
