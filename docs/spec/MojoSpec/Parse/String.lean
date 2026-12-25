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

:::readable MojoGrimoire.Parse.affixBounds MojoGrimoire.Parse.justifyFill MojoGrimoire.Parse.textDefaults MojoGrimoire.Parse.stringCall MojoGrimoire.Parse.receiverCall (pin := MojoGrimoire.Parse.borrowedTransfer) (pin := MojoGrimoire.Check.StringOp.signature)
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

:::readable MojoGrimoire.Parse.iterMember? MojoGrimoire.Parse.ownText MojoGrimoire.Parse.textMethod MojoGrimoire.Parse.textIndex
*Rule: a view as the receiver.* A view of a text takes the methods of a `String` that only
read it, `isnewline` and `is_codepoint_boundary`. A method that gives a view gives a
`StaticString` when the text is a literal or a `StaticString`. `format` writes a copy of
each view among its arguments. A subscript must name its unit, so `v[0]` has no
matching getter. An iterator over a text has methods of its own.
:::

:::readable MojoGrimoire.Parse.splitForm MojoGrimoire.Parse.unkeptPieces
*Rule: the parts of a text.* `split` with no argument cuts at whitespace, and one argument by
position is the separator. A statement that is only such a call keeps no reference
to the text.
:::

:::readable MojoGrimoire.Parse.TyEnv.stringConversion (pin := MojoGrimoire.Parse.TyEnv.printArg)
A declaration or local binding can hide a prelude name. When the
prelude constructor is selected, `String` borrows each writable
argument. For a String or a quoted literal `s`, the prelude conversions
`Int(s)` and `Bool(s)` use `s.__int__()` and `s.__bool__()`
respectively. For a pointer `p`, `Int(p)` is the address of its target.
:::

:::readable MojoGrimoire.Parse.TyEnv.stringTemporary (pin := MojoGrimoire.Parse.TyEnv.refResult)
Binding a reference to a computed String, or to an `Int` that `Int(s)`, `atol` or
`ord` reads from one, gives the value its own mutable storage. For example,
after `ref t = s.upper()`, appending to `t` leaves `s` unchanged.
A place or a returned reference keeps its location instead.
:::

:::readable MojoGrimoire.Parse.plainFormat
*Definition: a plain format.* `format` writes a text for C as its bytes. A format
that asks for a `repr`, or that is no literal, is outside the subset with such an
argument.
:::

:::readable MojoGrimoire.Parse.isSeveralRef
*Definition: the name of several functions.* Such a name has no meaning of its own, so it is
no part of a text either.
:::

```pins
MojoGrimoire.Parse.stringReceiver 18210516171381497575

MojoGrimoire.Parse.TyEnv.stringGetter 2138197802421958949

MojoGrimoire.Parse.affixBounds 12044741882129001921

MojoGrimoire.Parse.stringCall 11573717096956884925

MojoGrimoire.Parse.borrowedTransfer 2851006482523123299

MojoGrimoire.Check.StringOp.signature 5735482396127963972

MojoGrimoire.Parse.TyEnv.stringConversion 5760177712150233394

MojoGrimoire.Parse.TyEnv.printArg 10673639474956964556

MojoGrimoire.Parse.TyEnv.stringTemporary 12940167825762455573

MojoGrimoire.Parse.TyEnv.refResult 15841004928671540847

MojoGrimoire.Parse.textWriterFits 8512877916854697347

MojoGrimoire.Parse.textWriterName 16983214593945552698

MojoGrimoire.Check.textWriterMethod 5684101453718703871

MojoGrimoire.Check.printable 16998723516152850837

MojoGrimoire.Parse.ownText 8815707698918341388

MojoGrimoire.Parse.textMethod 8922224582979393661

MojoGrimoire.Parse.textIndex 374252786072820358

MojoGrimoire.Parse.justifyFill 15809150432275791842

MojoGrimoire.Parse.textDefaults 16095951882901999917

MojoGrimoire.Parse.receiverCall 3435105856103649640

MojoGrimoire.Parse.plainFormat 4384138569538637216

MojoGrimoire.Parse.splitForm 10232673772560209756

MojoGrimoire.Parse.unkeptPieces 4896707316742348180

MojoGrimoire.Parse.iterMember? 9743175927360161762

MojoGrimoire.Parse.isSeveralRef 9135251494532574285
```
