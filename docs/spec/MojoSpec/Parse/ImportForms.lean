import VersoManual
import MojoGrimoire.Parse.ImportForms
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The forms of an import" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.ModulePath MojoGrimoire.Parse.ImportForm MojoGrimoire.Parse.leadingDots MojoGrimoire.Parse.moduleParts MojoGrimoire.Parse.importedAs MojoGrimoire.Parse.importedModules MojoGrimoire.Parse.fromNames MojoGrimoire.Parse.importForm MojoGrimoire.Parse.readImport
*Definition: the forms of an import.*

$$`\begin{array}{lcl}
\mathit{import} & ::= & \mathsf{import}~\mathit{path}~[\mathsf{as}~x]~(,~\mathit{path}~[\mathsf{as}~x])^* \\
& \mid & \mathsf{from}~\mathit{module}~\mathsf{import}~\mathit{names} \\
& \mid & \mathsf{from}~\mathit{module}~\mathsf{import}~* \\
\mathit{path} & ::= & x~(.~x)^* \\
\mathit{module} & ::= & .^*~\mathit{path} \mid .^+ \\
\mathit{names} & ::= & \mathit{item}~(,~\mathit{item})^* \mid (\mathit{item}~(,~\mathit{item})^*~,^?) \\
\mathit{item} & ::= & x~[\mathsf{as}~x]
\end{array}`

The first form names modules, the second names of one module, and the third
every name of a module. Only a `from` may start its module with dots
(`leadingDots`). `as` gives what is imported another name, and then its own
name is not bound. A comma may follow the last name only inside parentheses.
:::

```pins

MojoGrimoire.Parse.ModulePath 2475747702273440374

MojoGrimoire.Parse.ImportForm 8852408426774135652

MojoGrimoire.Parse.leadingDots 8579957372127245732

MojoGrimoire.Parse.moduleParts 4627061065339544606

MojoGrimoire.Parse.importedAs 12654521459171600441

MojoGrimoire.Parse.importedModules 15150939395326263633

MojoGrimoire.Parse.fromNames 16134141448555369316

MojoGrimoire.Parse.importForm 8165718243545457770

MojoGrimoire.Parse.readImport 18172354482716397860
```
