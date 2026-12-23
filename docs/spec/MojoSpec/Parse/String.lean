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

:::readable MojoGrimoire.Parse.affixBounds MojoGrimoire.Parse.justifyFill MojoGrimoire.Parse.textDefaults MojoGrimoire.Parse.stringCall MojoGrimoire.Parse.receiverCall MojoGrimoire.Parse.textTy (pin := MojoGrimoire.Parse.borrowedTransfer) (pin := MojoGrimoire.Check.StringOp.signature)
Pass the receiver first. Borrow a transfer used by a read operation.
A quoted literal receiver calls the literal's own method, except for
a slice, which is the String's, and an operator on a literal calls its
own operator method. The copy of a literal is a literal of
the same text (`receiverCall`, `StringOp.literalResult`). The `__hash__`
of a String takes it into the hasher given. For `startswith` and `endswith` supply the missing byte bounds. With
only the affix, use `0` and `-1`. With the start present, use `-1`
for the end. For a padding method with only a width, supply a space as
the fill. A search with no start begins at 0, and a number is read in the
base 10 when none is given. Any other argument count is checked as written.
:::

:::readable MojoGrimoire.Parse.textWriterFits MojoGrimoire.Parse.textWriterName (pin := MojoGrimoire.Check.textWriterMethod) (pin := MojoGrimoire.Check.printable)
*Arguments of a writer.* Inference reads the types of the arguments of
`join` and `format` on text and names them in the callee when they fit:
`format` takes any value that can be written, and `join` a list or an
array whose elements can be written and copied, such as a `List[Int]`,
a list literal of Strings, or a list of lists. A list literal of list
literals does not fit `join`, though a variable holding the same lists
does: its elements have no type of their own yet.
:::

:::readable MojoGrimoire.Parse.TyEnv.stringConversion (pin := MojoGrimoire.Parse.TyEnv.printArg)
A declaration or local binding can hide a prelude name. When the
prelude constructor is selected, `String` borrows each writable
argument. For a String or a quoted literal `s`, the prelude conversions
`Int(s)` and `Bool(s)` use `s.__int__()` and `s.__bool__()`
respectively.
:::

:::readable MojoGrimoire.Parse.TyEnv.stringTemporary (pin := MojoGrimoire.Parse.TyEnv.refResult)
Binding a reference to a computed String, or to an `Int` that `Int(s)`, `atol` or
`ord` reads from one, gives the value its own mutable storage. For example,
after `ref t = s.upper()`, appending to `t` leaves `s` unchanged.
A place or a returned reference keeps its location instead.
:::

```pins
MojoGrimoire.Parse.stringReceiver 14682996496478040610

MojoGrimoire.Parse.TyEnv.stringGetter 8125486753774279292

MojoGrimoire.Parse.affixBounds 110590400012889482

MojoGrimoire.Parse.stringCall 15762367403644637437

MojoGrimoire.Parse.borrowedTransfer 1544456710207671378

MojoGrimoire.Check.StringOp.signature 14192423257748662138

MojoGrimoire.Parse.TyEnv.stringConversion 18353357425088993066

MojoGrimoire.Parse.TyEnv.printArg 15713684676731408411

MojoGrimoire.Parse.TyEnv.stringTemporary 5344316807387714617

MojoGrimoire.Parse.TyEnv.refResult 6470671071448787362

MojoGrimoire.Parse.receiverCall 14836613401402546773

MojoGrimoire.Parse.textTy 17877160816813405963

MojoGrimoire.Parse.justifyFill 16239890885667885474

MojoGrimoire.Parse.textWriterFits 2599058999581049045

MojoGrimoire.Parse.textWriterName 8449215510768682143

MojoGrimoire.Check.textWriterMethod 1066413194894463357

MojoGrimoire.Check.printable 394578785866903474

MojoGrimoire.Parse.textDefaults 1836006487708092190
```
