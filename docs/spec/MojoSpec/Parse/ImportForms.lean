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

MojoGrimoire.Parse.leadingDots 10050932989774001092

MojoGrimoire.Parse.moduleParts 1708734361063304079

MojoGrimoire.Parse.importedAs 16114320490399250161

MojoGrimoire.Parse.importedModules 4505980953035973002

MojoGrimoire.Parse.fromNames 7772590229001621449

MojoGrimoire.Parse.importForm 5146917542823877895

MojoGrimoire.Parse.readImport 159689661918848024
```
