import VersoManual
import MojoGrimoire.Soundness.ListUseGrammar
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "List names in scalar expressions" =>

:::moduleDocs
:::

A list local can appear as the base of an element read or as the argument of the standard library's `len`. An ordinary scalar variable cannot be the base of an element read in this fragment. The fragment also excludes passing an element to a `mut` parameter. A reference of the function can be read as an operand, but it is passed neither to a `mut` parameter nor to the standard library's `len`.

:::readable MojoGrimoire.Soundness.namesRef MojoGrimoire.Soundness.namesRef_nil
An operand names a reference when it is a variable that the reference names name. With no reference names, no operand names one.
:::

:::readable MojoGrimoire.Soundness.opNoRefMut MojoGrimoire.Soundness.NoMutableRef MojoGrimoire.Soundness.opNoRefMut_for MojoGrimoire.Soundness.NoMutableRef.owned MojoGrimoire.Soundness.opNoRefMut_nil
*Rule: a mutable reference.* The parameter and its actual argument are paired. When the parameter is `mut`, the argument is no variable that names a reference. A list of owned parameters trivially meets this rule, and so does every call when there are no reference names.
:::

:::readable MojoGrimoire.Soundness.opBuiltinLen MojoGrimoire.Soundness.opListUses MojoGrimoire.Soundness.opListUsesArgs MojoGrimoire.Soundness.opListUsesArgs_eq_all
*Definition: uses of list and reference names.* These conditions apply to a variable, an indexed variable and its index, the arguments of a call, or the operands of an operator. A variable is no list variable, and may be a reference. A call of the standard library's `len` of a variable names no reference. `len(x)` can read the entire list only when it names the standard library function; any other call passes no element and no reference to a `mut` parameter, and its arguments meet these conditions.
:::

:::readable MojoGrimoire.Soundness.opListUses_var MojoGrimoire.Soundness.opListUses_call MojoGrimoire.Soundness.opListUses_call_nil
A variable used as an operand is no list variable. A call that meets the conditions is the standard library's `len` of a variable that names no reference, or it passes no element and no reference to a `mut` parameter and has arguments that meet them. With no reference names, the condition on a call is the one that names none.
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

MojoGrimoire.Soundness.opNoRefMut 1502182177510530607

MojoGrimoire.Soundness.NoMutableRef 17374957706674211172

MojoGrimoire.Soundness.opNoRefMut_for 13773630853022618003

MojoGrimoire.Soundness.NoMutableRef.owned 17848963203919006562

MojoGrimoire.Soundness.opNoRefMut_nil 15402507412706439809

MojoGrimoire.Soundness.opBuiltinLen 14697599596542650

MojoGrimoire.Soundness.opListUses 6152999904505804522

MojoGrimoire.Soundness.opListUsesArgs 9381765681614269133

MojoGrimoire.Soundness.opListUsesArgs_eq_all 17018021598752673874

MojoGrimoire.Soundness.opListUses_var 13679872512367522953

MojoGrimoire.Soundness.opListUses_call 15961917766069184598

MojoGrimoire.Soundness.opListUses_call_nil 16318102075513730846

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
