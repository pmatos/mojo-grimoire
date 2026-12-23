import VersoManual
import MojoGrimoire.Parse.IndexOperand
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Scalar index operands" =>

:::moduleDocs
:::

An index on a name that hides a collection type can be a scalar
expression. In an annotation, a calculation involving a variable
can never produce a type.

:::readable MojoGrimoire.Parse.IndexOperand MojoGrimoire.Parse.IndexOperand.receiverTy MojoGrimoire.Parse.IndexOperand.computed MojoGrimoire.Parse.TyEnv.indexOperand MojoGrimoire.Parse.TyEnv.indexBinary (pin := MojoGrimoire.Parse.namedType) (pin := MojoGrimoire.Parse.Ty.bindBuiltin) (pin := MojoGrimoire.Check.typeNameError) (pin := MojoGrimoire.Check.hasMethod) (pin := MojoGrimoire.Check.methodUnaryTy) (pin := MojoGrimoire.Check.methodBinaryTy) (pin := MojoGrimoire.Parse.chooseBinary) (pin := MojoGrimoire.Parse.TyEnv.canPass) (pin := MojoGrimoire.Check.nameConverts) (pin := MojoGrimoire.Check.rightParam) (pin := MojoGrimoire.Check.Fit.misfit) (pin := MojoGrimoire.Check.funSig) (pin := MojoGrimoire.Parse.declaredMethod)
*Scalar indices in a type.* Resolve names in the scope of the
annotation. Take the type of each operand, without moving or reading
its value. Apply the ordinary operator rules to these types before
checking whether the index fits the getter. Thus `i + missing` with
an integer `i` and an undeclared `missing` gives `unknownVariable`.
A type operand that declares the method, as `String` declares `__mul__`
in `String * 2`, gives `typeMismatch`. One that lacks it gives
`missingMethod`.

An operator declared by a struct contributes the result of its
signature. For a binary operator, try the forward and then the
reflected method, checking that the types and conventions of their
parameters fit. The built-in methods of an integer literal are
overloaded. A Boolean argument gives `noMatchingMethod` in
`1 + True`, but `typeMismatch` in `i + True` with integer variable `i`.

Read operands from left to right. Literals are constant, and an
operation on constants is constant. In a type position the first
successful operation that uses a variable already gives `valueAsType`.
In `List[(i + 1) * missing]`, the sum therefore takes precedence over
the unknown name when `List` is an integer variable. In a value
expression, both the sum and the name are examined.

An operand can be a value or a type. A variable in scope hides a
type of its name. Otherwise a type used as the receiver of an
operator must have that method and supply an instance. A struct
type `S` without `__add__` gives `missingMethod` in `S + 1`.
In `Int + 1` the method exists but its receiver is a type, giving
`typeMismatch`. In `1 + S` the type argument gives `noMatchingMethod`.
:::

:::readable MojoGrimoire.Parse.TyEnv.indexArgument MojoGrimoire.Parse.TyEnv.indexMethod MojoGrimoire.Parse.TyEnv.sourceVar (pin := MojoGrimoire.Check.bindsSourceName) (pin := MojoGrimoire.Check.methodResolution) (pin := MojoGrimoire.Check.operatorMisfit) (pin := MojoGrimoire.Check.arityMisfit) (pin := MojoGrimoire.Check.funSig) (pin := MojoGrimoire.Parse.TyEnv.canPass) (pin := MojoGrimoire.Check.temporaryPassedMut) (pin := MojoGrimoire.Check.fnConverts) (pin := MojoGrimoire.Check.sameShape)
*Declared methods in a subscript.* Resolve the getter's signature
before its index and a selected operator's signature after its operands.
An operator must declare the right number of operands, including its
receiver. Count the arguments of a call against the other input
parameters. A missing argument gives
`arityMismatch` before an index of the wrong type gives `typeMismatch`.
Each argument has to match its parameter. A function variable may
rename the outer parameters of its type. A location bound by `ref`
or `mut` may also rename nested parameters. Neither may change a
parameter convention.

A mutable receiver or argument needs a writable location. A literal,
an arithmetic result or a read parameter gives `immutablePlace` there.
Use the innermost binding of a name. For example, with
`__neg__(mut self)` on `T`, the result in
`def(t: T, List: Int) thin -> List[-t]` fails at the negation.
With `mut t: T`, the negation succeeds and the result is dynamic.
:::

```pins
MojoGrimoire.Parse.TyEnv.sourceVar 9371032818588532443

MojoGrimoire.Check.bindsSourceName 13531871300622531402

MojoGrimoire.Parse.declaredMethod 16462348029933545871

MojoGrimoire.Parse.IndexOperand 17369199180871963182

MojoGrimoire.Parse.IndexOperand.receiverTy 11077922165867668564

MojoGrimoire.Parse.namedType 11020201862319995994

MojoGrimoire.Parse.Ty.bindBuiltin 17214075020988527458

MojoGrimoire.Check.typeNameError 17412471109579406270

MojoGrimoire.Check.hasMethod 10180643357037709369

MojoGrimoire.Check.methodUnaryTy 7495857156269472057

MojoGrimoire.Check.methodBinaryTy 10037846033912567083

MojoGrimoire.Parse.IndexOperand.computed 10767491335448842767

MojoGrimoire.Parse.TyEnv.indexOperand 17347215470606084642

MojoGrimoire.Parse.TyEnv.indexBinary 14513134355655486451

MojoGrimoire.Parse.chooseBinary 8502822333000006616

MojoGrimoire.Parse.TyEnv.canPass 1343145914710584574

MojoGrimoire.Check.nameConverts 13321803173816771379

MojoGrimoire.Check.rightParam 13346750587532084257

MojoGrimoire.Check.Fit.misfit 10517825702462861748

MojoGrimoire.Check.funSig 5461361956484039449

MojoGrimoire.Parse.TyEnv.indexArgument 14237965954656450847

MojoGrimoire.Parse.TyEnv.indexMethod 14036241374357389954

MojoGrimoire.Check.methodResolution 4610985746920235862

MojoGrimoire.Check.operatorMisfit 17224459516002925283

MojoGrimoire.Check.arityMisfit 10957337802406929653

MojoGrimoire.Check.temporaryPassedMut 15237807594116526412

MojoGrimoire.Check.fnConverts 2289109489082673979

MojoGrimoire.Check.sameShape 11174358405749541086
```
