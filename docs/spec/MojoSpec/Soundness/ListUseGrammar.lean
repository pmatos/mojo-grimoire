import VersoManual
import MojoGrimoire.Soundness.ListUseGrammar
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "List names in scalar expressions" =>

:::moduleDocs
:::

A list local can appear as the base of an element read or as the argument of the standard library's `len`. An ordinary scalar variable cannot be the base of an element read in this fragment. The fragment also excludes passing an element to a `mut` parameter.

:::readable MojoGrimoire.Soundness.opBuiltinLen MojoGrimoire.Soundness.opListUses MojoGrimoire.Soundness.opListUsesArgs MojoGrimoire.Soundness.opListUsesArgs_eq_all
*Definition: uses of list names.* These conditions apply to a variable, an indexed variable and its index, the arguments of a call, or the operands of an operator. `len(x)` can read the entire list only when it names the standard library function.
:::

:::readable MojoGrimoire.Soundness.opNoElemMut MojoGrimoire.Soundness.NoMutableElement MojoGrimoire.Soundness.opNoElemMut_for MojoGrimoire.Soundness.NoMutableElement.owned
*Rule: a mutable argument.* The parameter and its actual argument are paired. When the parameter is `mut`, the argument cannot be a subscript. A list of owned parameters trivially meets this rule.
:::

:::readable MojoGrimoire.Soundness.opNoElemMut_noElem MojoGrimoire.Soundness.opNoElemMut_scalar MojoGrimoire.Soundness.opListUses_of_scalar MojoGrimoire.Soundness.opListUsesArgs_of_scalar
Arguments of which none is a subscript never pass a list element mutably. The expressions and argument lists of the scalar grammar contain no subscript, and those that name a list local only in `len` meet these restrictions.
:::

```pins
MojoGrimoire.Soundness.opBuiltinLen 14697599596542650

MojoGrimoire.Soundness.opListUses 5647111887261126666

MojoGrimoire.Soundness.opListUsesArgs 7051422256168090429

MojoGrimoire.Soundness.opListUsesArgs_eq_all 15174796319184779279

MojoGrimoire.Soundness.opNoElemMut 14714150534951349731

MojoGrimoire.Soundness.NoMutableElement 8720865703858400303

MojoGrimoire.Soundness.opNoElemMut_for 14392415044100566903

MojoGrimoire.Soundness.NoMutableElement.owned 13571052143076551259

MojoGrimoire.Soundness.opNoElemMut_noElem 3525492628609409439

MojoGrimoire.Soundness.opNoElemMut_scalar 2947791157365316706

MojoGrimoire.Soundness.opListUses_of_scalar 18396687594513448004

MojoGrimoire.Soundness.opListUsesArgs_of_scalar 10304336030922413941
```
