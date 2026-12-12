import VersoManual
import MojoGrimoire.Soundness.ListUseGrammar
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "List names in scalar expressions" =>

:::moduleDocs
:::

A list local can appear as the base of an element read or as the argument of the standard library's `len`. An ordinary scalar variable cannot be the base of an element read in this fragment. The fragment also excludes passing an element to a `mut` parameter. A reference of the function can be read as an operand and passed to a `mut` parameter, as a variable can.

:::readable MojoGrimoire.Soundness.opBuiltinLen MojoGrimoire.Soundness.opListUses MojoGrimoire.Soundness.opListUsesArgs MojoGrimoire.Soundness.opListUsesArgs_eq_all
*Definition: uses of list and reference names.* These conditions apply to a variable, an indexed variable and its index, the arguments of a call, or the operands of an operator. A variable is no list variable, and may be a reference. `len(x)` can read the entire list only when it names the standard library function; any other call passes no element to a `mut` parameter, and its arguments meet these conditions.
:::

:::readable MojoGrimoire.Soundness.opListUses_var MojoGrimoire.Soundness.opListUses_call
A variable used as an operand is no list variable. A call that meets the conditions is the standard library's `len` of a variable, or it passes no element to a `mut` parameter and has arguments that meet them.
:::

:::readable MojoGrimoire.Soundness.noElementMut MojoGrimoire.Soundness.noElementMut_for MojoGrimoire.Soundness.opNoElemMut MojoGrimoire.Soundness.NoMutableElement MojoGrimoire.Soundness.opNoElemMut_for MojoGrimoire.Soundness.NoMutableElement.owned
*Rule: a mutable argument.* Ordinary calls pair each argument with its parameter. Explicit initializers start this pairing after the receiver. When the parameter is `mut`, the argument cannot be a subscript. A list of owned parameters trivially meets this rule.
:::

:::readable MojoGrimoire.Soundness.opNoElemMut_noElem MojoGrimoire.Soundness.opNoElemMut_scalar MojoGrimoire.Soundness.opListUses_of_scalar MojoGrimoire.Soundness.opListUsesArgs_of_scalar
Arguments of which none is a subscript never pass a list element mutably. The expressions and argument lists of the scalar grammar contain no subscript, and those that name a list local only in `len` meet these restrictions, with no reference names.
:::

:::readable MojoGrimoire.Soundness.refNames MojoGrimoire.Soundness.refNamesBlock
*Definition: the reference names of a function.* The names that the `ref` bindings of a statement or a block declare, in its nested blocks too.
:::

```pins
MojoGrimoire.Soundness.opBuiltinLen 8813059973038459222

MojoGrimoire.Soundness.opListUses 14647896751018850632

MojoGrimoire.Soundness.opListUsesArgs 9381765681614269133

MojoGrimoire.Soundness.opListUsesArgs_eq_all 17018021598752673874

MojoGrimoire.Soundness.opListUses_var 13679872512367522953

MojoGrimoire.Soundness.opListUses_call 913791849296777384

MojoGrimoire.Soundness.opNoElemMut 9778596934818658740

MojoGrimoire.Soundness.NoMutableElement 8720865703858400303

MojoGrimoire.Soundness.opNoElemMut_for 14392415044100566903

MojoGrimoire.Soundness.NoMutableElement.owned 13571052143076551259

MojoGrimoire.Soundness.opNoElemMut_noElem 3525492628609409439

MojoGrimoire.Soundness.opNoElemMut_scalar 2947791157365316706

MojoGrimoire.Soundness.opListUses_of_scalar 16085653352669744189

MojoGrimoire.Soundness.opListUsesArgs_of_scalar 5047882248769969630

MojoGrimoire.Soundness.refNames 10981657631039501710

MojoGrimoire.Soundness.refNamesBlock 11789894735754096202

MojoGrimoire.Soundness.noElementMut 16868477930346729386

MojoGrimoire.Soundness.noElementMut_for 6543176796615258743
```
