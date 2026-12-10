import VersoManual
import MojoGrimoire.Soundness.ListUseGrammar
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "List names in scalar expressions" =>

:::moduleDocs (fingerprint := "2736490152519899363")
:::

A list local can appear as the base of an element read or as the argument of the standard library's `len`. An ordinary scalar variable cannot be the base of an element read in this fragment. The fragment also excludes passing an element to a `mut` parameter.

:::readable MojoGrimoire.Soundness.namesRef MojoGrimoire.Soundness.namesRef_nil (fingerprint := "7071568570341051123")
An operand names a reference when it is a variable that the reference names name. With no reference names, no operand names one.
:::

:::readable MojoGrimoire.Soundness.opBuiltinLen MojoGrimoire.Soundness.opListUses MojoGrimoire.Soundness.opListUsesArgs MojoGrimoire.Soundness.opListUsesArgs_eq_all (fingerprint := "11075666931260880104")
*Definition: uses of list and reference names.* These conditions apply to a variable, an indexed variable and its index, the arguments of a call, or the operands of an operator. A variable is neither a list variable nor a reference. `len(x)` can read the entire list only when it names the standard library function and its argument names no reference.
:::

:::readable MojoGrimoire.Soundness.opListUses_var (fingerprint := "9659658488712276886")
A variable used as an operand is neither a list variable nor a reference.
:::

:::readable MojoGrimoire.Soundness.opNoElemMut MojoGrimoire.Soundness.NoMutableElement MojoGrimoire.Soundness.opNoElemMut_for MojoGrimoire.Soundness.NoMutableElement.owned (fingerprint := "16267183382858712191")
*Rule: a mutable argument.* The parameter and its actual argument are paired. When the parameter is `mut`, the argument cannot be a subscript. A list of owned parameters trivially meets this rule.
:::

:::readable MojoGrimoire.Soundness.opNoElemMut_noElem MojoGrimoire.Soundness.opNoElemMut_scalar MojoGrimoire.Soundness.opListUses_of_scalar MojoGrimoire.Soundness.opListUsesArgs_of_scalar (fingerprint := "1560259547920091001")
Arguments of which none is a subscript never pass a list element mutably. The expressions and argument lists of the scalar grammar contain no subscript, and those that name a list local only in `len` meet these restrictions, with no reference names.
:::

:::readable MojoGrimoire.Soundness.refNames MojoGrimoire.Soundness.refNamesBlock (fingerprint := "7088159081912244043")
*Definition: the reference names of a function.* The names that the `ref` bindings of a statement or a block declare, in its nested blocks too.
:::
