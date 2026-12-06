import VersoManual
import MojoGrimoire.Check.ElaborationDropListArg
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Passing a wrapped list literal" =>

:::moduleDocs (fingerprint := "13881902638428304508")
:::

A list literal argument that is not of `Int`s may be wrapped itself, and then is passed as a value. The literal passed as a literal agrees with the literal passed as a value, so the two track by passing a value. The one exception is a literal with no type that holds an empty literal, where no list or array fits: it is rejected at once, and the wrapping, checked as a value, gives a list or an array, which does not fit either.

:::readable MojoGrimoire.Check.TypeCleanup.holdsEmpty_list MojoGrimoire.Check.TypeCleanup.holdsEmpty_other MojoGrimoire.Check.TypeCleanup.empty_wraps MojoGrimoire.Check.TypeCleanup.anyEmpty_wraps MojoGrimoire.Check.TypeCleanup.EmptyMisfit (fingerprint := "8788507622008262851")
*Definition: an empty misfit.* A literal holds an empty literal when it is empty or one of its elements holds one; nothing else does. A wrapping holds one only where the expression it wraps does, since a wrapped literal is no literal. An empty misfit is a literal with no type that holds an empty literal, passed where no list or array fits.
:::

:::readable MojoGrimoire.Check.TypeCleanup.unknown_listTy MojoGrimoire.Check.TypeCleanup.wrappedUnknown_listTy MojoGrimoire.Check.TypeCleanup.locOf_list (fingerprint := "17280634773011996785")
A literal with no type, wrapped or not, is a list or an array when it is accepted, and points nowhere.
:::

:::readable MojoGrimoire.Check.TypeCleanup.valueArm MojoGrimoire.Check.TypeCleanup.passExprArg_none MojoGrimoire.Check.TypeCleanup.resultCopyLast_same (fingerprint := "1688510961789055841")
*Definition: passing an unlocated value.* A value that is no string and points nowhere is passed by checking it as a value, rejecting it for a parameter that needs a place, and reading it late. Checking a value and then its type agrees with checking the value and fitting the type it gives.
:::

:::readable MojoGrimoire.Check.TypeCleanup.litTy_same MojoGrimoire.Check.TypeCleanup.passValue_good MojoGrimoire.Check.TypeCleanup.nestedLocs_list MojoGrimoire.Check.TypeCleanup.listArg_value (fingerprint := "9433539857555830153")
A list literal argument that is not of `Int`s and no empty misfit is given the type of the literal as a value. A value passed by `read`, `ref` or `var` is accepted as one, and such a literal reads nothing late of its own. So the literal passed as a literal agrees with the literal passed as a value.
:::

:::readable MojoGrimoire.Check.TypeCleanup.listArg_fails MojoGrimoire.Check.TypeCleanup.value_listFails (fingerprint := "14334886222347591390")
An empty misfit fails as a literal argument, and an unlocated value whose check gives a list or an array fails where no list or array fits.
:::

:::readable MojoGrimoire.Check.TypeCleanup.withDropsOf_list MojoGrimoire.Check.TypeCleanup.listArg_common MojoGrimoire.Check.TypeCleanup.listArg_tracks (fingerprint := "1464959944177894539")
A wrapping of a list literal is the literal with wrapped elements, or that literal under releases. Either way, a list literal argument that is not of `Int`s tracks it: by passing a value when it is no empty misfit, and else because both fail.
:::
