import VersoManual
import MojoGrimoire.Check.PlaceCases
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What validation does with a place, case by case" =>

:::moduleDocs
:::

Validation finds the variable of a place, types and shapes the place by
its form, reads or copies it, requires it initialized, unchanged since a
point or mutable, and locates it as an argument. Each fact below states
one case; the missing getter, the typing and the indices of a place, and
the subscript of an array, have their cases here too.

:::readable MojoGrimoire.Check.findVar_run MojoGrimoire.Check.lookup_run
Finding a variable gives the innermost one of its name and changes nothing; looking one up fails when there is none.
:::

:::readable MojoGrimoire.Check.placeTy_var MojoGrimoire.Check.placeTy_field MojoGrimoire.Check.placeTy_index MojoGrimoire.Check.placeTy_transferred MojoGrimoire.Check.shapeOf_var MojoGrimoire.Check.shapeOf_field MojoGrimoire.Check.shapeOf_index MojoGrimoire.Check.shapeOf_transferred
A variable has its own type and shape; a field, unless a struct's name lacks it, the type its struct declares and the shape of its base with the field; an element the type of an element and the shape of its base with an element step; `q^` the type and shape of `q`.
:::

:::readable MojoGrimoire.Check.splitPlace_var MojoGrimoire.Check.splitPlace_field MojoGrimoire.Check.indexed_var MojoGrimoire.Check.indexed_field MojoGrimoire.Check.indicesOf_atVar MojoGrimoire.Check.indicesOf_atField MojoGrimoire.Check.checkIndices_eq MojoGrimoire.Check.throughGetter_index_var MojoGrimoire.Check.checkIndices_var
A variable is its own root with an empty path, and a field extends the path of its base unless the base goes through an element. A variable and a field add no index to check; checking a place's indices types each place it indexes as it goes, unless the place goes through a struct's getter. An element of a variable whose type declares neither a getter nor a setter goes through none, and a variable has no index to check.
:::

:::readable MojoGrimoire.Check.requireInit_eq MojoGrimoire.Check.flowThrow_run
Requiring a place initialized rejects, where ownership is validated, a place with a part uninitialized, moved out or built from its fields; such a rejection changes nothing elsewhere.
:::

:::readable MojoGrimoire.Check.readPlace_eq MojoGrimoire.Check.copyPlace_eq MojoGrimoire.Check.usePlace_true MojoGrimoire.Check.usePlace_false
Reading a place types it, then requires it initialized, or, through a reference, the reference valid and the same place in every place it may point into initialized. Copying reads it and requires an implicit copy. A place is used by reference or copied.
:::

:::readable MojoGrimoire.Check.intIndexed_of_shape MojoGrimoire.Check.rejectIntElem_of_not
A place whose shape is the same in every state, as that of a variable and its fields is, and has no element of an `Int`, is not read through one, and passing it rejects nothing on that count.
:::

:::readable MojoGrimoire.Check.requireMutable_eq MojoGrimoire.Check.canChange_readOnly
Requiring a place mutable rejects unless its variable's access may change and the place is not reached through a transfer. A `read` access may not change.
:::

:::readable MojoGrimoire.Check.requireUnchanged_eq MojoGrimoire.Check.passedPlace_eq MojoGrimoire.Check.placeShape_eq
Requiring a place unchanged looks, if anything changed since, at the shape of each place it may be. A place passed to a call is passed as the places it may be, with their shapes, which are those found where a shape is found.
:::

:::readable MojoGrimoire.Check.subscriptsMutable_eq MojoGrimoire.Check.mayChange_eq
A place reached through a transfer is not passed on mutably; any other is when its variable is found and its access lets a subscript change it.
:::

:::readable MojoGrimoire.Check.missingGetter_none MojoGrimoire.Check.missingGetter_some MojoGrimoire.Check.rejectMissingGetter_run MojoGrimoire.Check.rejectMissingGetter_some MojoGrimoire.Check.rejectMissingGetter_none MojoGrimoire.Check.rejectMissingGetter_never MojoGrimoire.Check.rejectMissingGetter_list
*Rule: the missing getter of a read subscript.* A subscript of a struct
that declares a setter and no getter gives the error of the setter's
signature, resolved from the structs that the declarations resolve in
their order, or else `missingMethod` of `__getitem__`, when it is read; a subscript of any other type, or of no
known type, gives none. The check that rejects it takes those structs
from the state, and throws that error when there is one, and otherwise
does nothing. A type that has no missing getter from any structs
resolved is never rejected: a list has no setter, so the check does
nothing for a subscript of a list.
:::

:::readable MojoGrimoire.Check.typePlace_var MojoGrimoire.Check.typePlace_field MojoGrimoire.Check.typePlace_index MojoGrimoire.Check.typePlace_transferred
*Rule: typing a place, one form at a time.* A place that is a variable is
looked up. A field that a struct's name lacks is rejected; any other
types the place it is in, then its own type. A
subscript types the place it indexes, rejects a receiver whose type has a
setter and no getter, checks its index, and gives the type of the element
read. A transferred place types the place, and rejects a transfer of a
place with no origin of its own, or of one that may not change, unless
values of its type are used by value.
:::

:::readable MojoGrimoire.Check.indicesOf_index MojoGrimoire.Check.indicesOf_transferred
*Rule: the indices of a place, one form at a time.* A variable and a field
are covered above. A
subscript checks the indices of the place it indexes, types that place
when it is asked to, and must then find a type that can be indexed and is
not a struct with a setter and no getter, then rejects a receiver
whose type has a setter and no getter, checks its index as an `Int`,
records a change of an array that may change, and rejects a constant
index that is negative or past the last element. A transferred place
needs an origin of its own, checks its indices, and needs a value that may
be transferred out.
:::

:::readable MojoGrimoire.Check.subscript_def
*Rule: the subscript of an array.* Once its index is evaluated, a
subscript requires that no later change invalidates the place, and records
a change of an array that may change.
:::

:::readable MojoGrimoire.Check.rejectLackedMember_typed
The rule of a member that a struct's name lacks passes every member of a place that has a type.
:::

:::readable MojoGrimoire.Check.rejectNoneCopy_run
The rule of no copy of `None` first applies the rule of a member that a struct's name lacks, then types the place without changing the state: a type of `None` is rejected.
:::

```pins
MojoGrimoire.Check.findVar_run 5508393839263625318

MojoGrimoire.Check.lookup_run 14666286062649886168

MojoGrimoire.Check.placeTy_var 5139578201032874625

MojoGrimoire.Check.placeTy_field 12617185958583645653

MojoGrimoire.Check.placeTy_index 853677948535386410

MojoGrimoire.Check.placeTy_transferred 9291744130969323640

MojoGrimoire.Check.shapeOf_var 948749687132307492

MojoGrimoire.Check.shapeOf_field 10859218779670827649

MojoGrimoire.Check.shapeOf_index 14222163841101230796

MojoGrimoire.Check.shapeOf_transferred 17978777733015041820

MojoGrimoire.Check.splitPlace_var 16715100020865218087

MojoGrimoire.Check.splitPlace_field 5188206043085578019

MojoGrimoire.Check.indexed_var 15794122312232661405

MojoGrimoire.Check.indexed_field 15391053958415835725

MojoGrimoire.Check.indicesOf_atVar 263894870335298348

MojoGrimoire.Check.indicesOf_atField 2246164827962540772

MojoGrimoire.Check.checkIndices_eq 15801169175032885418

MojoGrimoire.Check.requireInit_eq 8665350462676604320

MojoGrimoire.Check.flowThrow_run 5067181093738440921

MojoGrimoire.Check.readPlace_eq 7934487294464964114

MojoGrimoire.Check.copyPlace_eq 17487756443493778457

MojoGrimoire.Check.usePlace_true 6628225055831662925

MojoGrimoire.Check.usePlace_false 2766552715033432927

MojoGrimoire.Check.intIndexed_of_shape 12047077563977732768

MojoGrimoire.Check.rejectIntElem_of_not 5403940315279626207

MojoGrimoire.Check.requireMutable_eq 17309198787757640608

MojoGrimoire.Check.canChange_readOnly 8655836517779586868

MojoGrimoire.Check.requireUnchanged_eq 8371677814451071152

MojoGrimoire.Check.passedPlace_eq 2360597582988025647

MojoGrimoire.Check.placeShape_eq 1516255138968311090

MojoGrimoire.Check.subscriptsMutable_eq 9678026886063726207

MojoGrimoire.Check.mayChange_eq 9004986341455646514

MojoGrimoire.Check.missingGetter_none 14588200673440031022

MojoGrimoire.Check.missingGetter_some 7843970261053512882

MojoGrimoire.Check.rejectMissingGetter_some 9897747493519699835

MojoGrimoire.Check.rejectMissingGetter_none 12612882306589072616

MojoGrimoire.Check.rejectMissingGetter_list 4663534106565850544

MojoGrimoire.Check.typePlace_var 36405565826371838

MojoGrimoire.Check.typePlace_field 10165361035961567726

MojoGrimoire.Check.typePlace_index 15734009435555320517

MojoGrimoire.Check.typePlace_transferred 10218132451497829500

MojoGrimoire.Check.indicesOf_index 6586492201049247931

MojoGrimoire.Check.indicesOf_transferred 15985541858452727139

MojoGrimoire.Check.subscript_def 6139517631381420309

MojoGrimoire.Check.throughGetter_index_var 8317835520597012361

MojoGrimoire.Check.checkIndices_var 5050689740956684671

MojoGrimoire.Check.rejectMissingGetter_run 14833140967759582022

MojoGrimoire.Check.rejectMissingGetter_never 14959258502891221558

MojoGrimoire.Check.rejectLackedMember_typed 11079764269614693985

MojoGrimoire.Check.rejectNoneCopy_run 3235762661983904060
```
