import VersoManual
import MojoGrimoire.Soundness.ListUseGrammar
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "List names in scalar expressions" =>

:::moduleDocs
:::

A list local can appear as the base of an element read or as the argument of the standard library's `len`. An ordinary scalar variable cannot be the base of an element read in this fragment. The fragment also excludes passing an element to a `mut` parameter.

:::readable MojoGrimoire.Soundness.namesRef MojoGrimoire.Soundness.namesRef_nil
An operand names a reference when it is a variable that the reference names name. With no reference names, no operand names one.
:::

:::readable MojoGrimoire.Soundness.opBuiltinLen MojoGrimoire.Soundness.opListUses MojoGrimoire.Soundness.opListUsesArgs MojoGrimoire.Soundness.opListUsesArgs_eq_all
*Definition: uses of list and reference names.* These conditions apply to a variable, an indexed variable and its index, the arguments of a call, or the operands of an operator. A variable is neither a list variable nor a reference. `len(x)` can read the entire list only when it names the standard library function and its argument names no reference.
:::

:::readable MojoGrimoire.Soundness.opListUses_var
A variable used as an operand is neither a list variable nor a reference.
:::

:::readable MojoGrimoire.Soundness.opNoElemMut MojoGrimoire.Soundness.NoMutableElement MojoGrimoire.Soundness.opNoElemMut_for MojoGrimoire.Soundness.NoMutableElement.owned
*Rule: a mutable argument.* The parameter and its actual argument are paired. When the parameter is `mut`, the argument cannot be a subscript. A list of owned parameters trivially meets this rule.
:::

:::readable MojoGrimoire.Soundness.opNoElemMut_noElem MojoGrimoire.Soundness.opNoElemMut_scalar MojoGrimoire.Soundness.opListUses_of_scalar MojoGrimoire.Soundness.opListUsesArgs_of_scalar
Arguments of which none is a subscript never pass a list element mutably. The expressions and argument lists of the scalar grammar contain no subscript, and those that name a list local only in `len` meet these restrictions, with no reference names.
:::

:::readable MojoGrimoire.Soundness.refNames MojoGrimoire.Soundness.refNamesBlock
*Definition: the reference names of a function.* The names that the `ref` bindings of a statement or a block declare, in its nested blocks too.
:::

```pins
MojoGrimoire.Soundness.namesRef 15908165716011960850

MojoGrimoire.Soundness.namesRef_nil 8710859188725507674

MojoGrimoire.Soundness.opBuiltinLen 14697599596542650

MojoGrimoire.Soundness.opListUses 9835840736037642120

MojoGrimoire.Soundness.opListUsesArgs 9381765681614269133

MojoGrimoire.Soundness.opListUsesArgs_eq_all 17018021598752673874

MojoGrimoire.Soundness.opListUses_var 9659658488712276886

MojoGrimoire.Soundness.opNoElemMut 14714150534951349731

MojoGrimoire.Soundness.NoMutableElement 8720865703858400303

MojoGrimoire.Soundness.opNoElemMut_for 14392415044100566903

MojoGrimoire.Soundness.NoMutableElement.owned 13571052143076551259

MojoGrimoire.Soundness.opNoElemMut_noElem 3525492628609409439

MojoGrimoire.Soundness.opNoElemMut_scalar 2947791157365316706

MojoGrimoire.Soundness.opListUses_of_scalar 16085653352669744189

MojoGrimoire.Soundness.opListUsesArgs_of_scalar 5047882248769969630

MojoGrimoire.Soundness.refNames 5688669949236532400

MojoGrimoire.Soundness.refNamesBlock 11789894735754096202
```
