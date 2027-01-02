import VersoManual
import MojoGrimoire.Parse.Nested
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The syntax of functions inside functions: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.captureModes MojoGrimoire.Parse.captures MojoGrimoire.Parse.restOfCaptures MojoGrimoire.Parse.notCaptures
*Definition: capture lists.*
$$`\begin{array}{lcl}
\mathit{captures} & ::= & \{\,(\mathit{capture}~,)^*~\mathit{capture}^?\,\} \\
\mathit{capture} & ::= & \mathit{mode}~x\,\hat{}^{\,?} \mid \mathit{mode} \mid \mathsf{var}\,\hat{}~x^? \mid x\,\hat{}^{\,?} \\
\mathit{mode} & ::= & \mathsf{imm} \mid \mathsf{mut} \mid \mathsf{ref} \mid \mathsf{var} \mid \mathsf{read}
\end{array}`
`x` alone is `imm x`, and `x^` alone is `var x^`. A list in which something else
follows an entry, such as `{x: Int}` or `{deinit x}`, has the error `invalidCapture`
where the function stands, whatever its other entries are.
:::

:::readable MojoGrimoire.Parse.withOwnParams MojoGrimoire.Parse.nestedRaising MojoGrimoire.Parse.nestedRest MojoGrimoire.Parse.nestedHead
*Definition: a `def` in a block.*
$$`\mathit{nested} ::= \mathit{decorator}^*~\mathsf{def}~f~\mathit{tparams}^?(\mathit{param}^*)~\mathit{effects}~\mathit{captures}^?~(\to \mathit{result})^?~(\mathsf{where}~\mathit{claim})^*~\mathit{block}`
A claim may have a message, as in any function. Its parameters are in scope in its result and its body, `*xs` as `xs`, and its name
in the statements after it. Its effects are `raises` and `abi(s)`, as those of any
function.
:::

:::readable MojoGrimoire.Parse.bareParams MojoGrimoire.Parse.lambdaRest
*Definition: `lambda`.*
$$`\mathit{lambda} ::= \mathsf{lambda}~([\mathit{ctparam}^*])^?~(\,(\mathit{param}^*) \mid (x~,)^*~x^?\,)~\mathit{effects}~\mathit{captures}^?~(\to \mathit{result})^?~:~e`
It extends as far to the right as it can. For example,
`lambda (a: Int) {imm x} -> Int: a + x` is a function of `a` that reads `x`. Its
body knows a parameter `*xs` as `xs`. The body is no assignment: in `f = lambda (): x = e` the whole
`lambda` is a target, and in brackets the `=` is a syntax error.
:::

```pins
MojoGrimoire.Parse.captureModes 5689708897018944513

MojoGrimoire.Parse.captures 2785205087568758734

MojoGrimoire.Parse.withOwnParams 9510285066001483666

MojoGrimoire.Parse.nestedRest 5851663868101671587

MojoGrimoire.Parse.nestedHead 2094566305208741745

MojoGrimoire.Parse.bareParams 14536777340411631128

MojoGrimoire.Parse.lambdaRest 13158524256132107295

MojoGrimoire.Parse.restOfCaptures 4438121139780347839

MojoGrimoire.Parse.notCaptures 320492584103611882

MojoGrimoire.Parse.nestedRaising 13011368104971551721
```
