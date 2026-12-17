import VersoManual
import MojoGrimoire.Parse.String
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Choosing String operations" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.stringReceiver MojoGrimoire.Parse.TyEnv.stringGetter
An operation applied to a String place reads the place with its
arguments. When a call produces the receiver, evaluate the call there,
including in a loop condition or a short-circuited operand. A getter
that supplies a String is itself an operand. For example, in
`record[0].upper()` the operation takes the String that the getter
returns.
:::

:::readable MojoGrimoire.Parse.affixBounds MojoGrimoire.Parse.stringCall (pin := MojoGrimoire.Parse.borrowedTransfer) (pin := MojoGrimoire.Check.StringOp.signature)
Pass the receiver first. Borrow a transfer used by a read operation.
For `startswith` and `endswith` supply the missing byte bounds. With
only the affix, use `0` and `-1`. With the start present, use `-1`
for the end. Any other argument count is checked as written.
:::

:::readable MojoGrimoire.Parse.TyEnv.stringConversion (pin := MojoGrimoire.Parse.TyEnv.printArg)
A declaration or local binding can hide a prelude name. When the
prelude constructor is selected, `String` borrows each writable
argument. For a String `s`, the prelude conversions `Int(s)` and
`Bool(s)` use `s.__int__()` and `s.__bool__()` respectively.
:::

:::readable MojoGrimoire.Parse.TyEnv.stringTemporary (pin := MojoGrimoire.Parse.TyEnv.refResult)
Binding a reference to a computed String or to the result of its
conversion to `Int` gives the value its own mutable storage. For example,
after `ref t = s.upper()`, appending to `t` leaves `s` unchanged.
A place or a returned reference keeps its location instead.
:::

```pins
MojoGrimoire.Parse.stringReceiver 12208058626008464052

MojoGrimoire.Parse.TyEnv.stringGetter 12687308456802993645

MojoGrimoire.Parse.affixBounds 110590400012889482

MojoGrimoire.Parse.stringCall 12369354452061395561

MojoGrimoire.Parse.borrowedTransfer 2173478918816833998

MojoGrimoire.Check.StringOp.signature 18298473371551741986

MojoGrimoire.Parse.TyEnv.stringConversion 18168936351842861564

MojoGrimoire.Parse.TyEnv.printArg 10001131564568645482

MojoGrimoire.Parse.TyEnv.stringTemporary 16709403379735359353

MojoGrimoire.Parse.TyEnv.refResult 13520721378280132895
```
