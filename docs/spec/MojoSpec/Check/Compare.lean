import VersoManual
import MojoGrimoire.Check.Compare
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Compare`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Comparisons: readable blocks" =>

:::moduleDocs
:::

The comparisons of arrays and of lists, and the misfits of a binary
operator found from the types of its operands.

Two arrays compare with `<`, `<=`, `>`, `>=`, `==` and `!=`, which `Array`
declares, and two lists with `==` and `!=`, which `List` declares, when
they have the same type and their element type conforms to `Comparable`,
or for `==` and `!=` to `Equatable`: `Int`, `Bool`, arrays of them and,
for `==` and `!=`, lists of them (`seqCompare`). Each operand is passed
by reference, as these methods take a `read` argument: a place is read,
uncopied (`byRef`). Another type is a type mismatch, found from the
operands' types, as an `Int` or a `Bool` compared with an array or a list
is; an element type that does not conform, `None` or, to order them, a
list, is Mojo's "violated constraint", `violatedConstraint`,
found the same way. A list has no order: it lacks the methods
(`missingMethod`).

A literal operand is converted to the type of the other operand, element
by element, as a call converts its argument: a literal on
the right to the type of the left operand, and one on the left to the
type of the right operand, unless that is a literal too or its
comparison does not conform (`convertsTo`, `literalFits`, `operandFit`).
Inference gives a literal that fits that type, and validation checks
one on the right against the parameter of the method (`rightParam`). One
that does not fit is a type mismatch, found before the elements are
built. An empty list built by `List[u]()` is an operand of type
`List[u]`, so a literal beside it is converted to that type like one
beside a named list. A comparison with a literal that holds a place
whose value is not implicitly copyable is checked without conversion,
unless that conversion decides its order (`keepsBefore`): one on the
left that fits a right operand that is no literal, or is `List[u]()`, is
converted, and its copy comes as its elements are built; one on the
right that does not fit is a type mismatch, and one that fits an array
whose comparison does not conform is the method's `violatedConstraint`,
both found before its elements are built. A
literal on the left that holds an inner literal of another length than
one where an `Int` is expected is converted too, and its constraint fails
when the call is instantiated. An element type that holds a struct
stays unconverted. A literal that would initialize a `Bool` goes to
the rule for Boolean initializers (`boolConversion`).
A list of structs compared with an empty literal, `List[P]() == []`, is
a type mismatch where Mojo gives `violatedConstraint`.
So is a `Bool` compared with one, in the type phase (`boolLiteralMisfit`).

:::readable MojoGrimoire.Check.binaryMisfit
*Rule: the misfit of a binary operator from its operands' types.* An
operator whose left operand's type lacks the operator's method is
`missingMethod` of that type and method; for $`\mathsf{and}` and
$`\mathsf{or}`, so is a right operand whose type lacks `__bool__`. Otherwise the misfit is that of a comparison of arrays or lists
(`seqMisfit`).
:::

:::readable MojoGrimoire.Check.convertsTo MojoGrimoire.Check.literalFits MojoGrimoire.Check.elemsFit
*Rule: a literal that fits the other operand's type.* A comparison
converts a literal operand to the type $`t` of its other operand when it
compares $`t` (`seqCompare`) and $`t` is an array, or a list compared by
$`==` or $`!=`, the methods a list has. A literal on the left is
converted only when the comparison of $`t` also conforms: beside an
array of lists ordered, it keeps its own type. The literal fits $`t`
element by element, as a call converts its argument: an array of $`n`
elements of $`u` takes $`n` elements that each fit $`u`; a list of $`u`
any number of them; and a number type, whose initializer from a literal
takes numbers of it, any number of elements that fit
the type, their count checked later. An integer literal fits every number type. A function element
fits a type to which its name could convert, and a quoted literal a
`String`. Any other element fits
only its own type, as the operand's form gives it, and so does a literal
that has a type, such as `List[u]()` or one that inference typed. A literal fits no
other type. A $`\mathsf{Bool}` expected of a literal leaves the fit unknown
for `boolConversion` to decide. The fit of an element whose form gives
no type is also unknown, and so is that of a literal with an unknown element
and no element that does not fit. An inner literal of another length
than one where an $`\mathsf{Int}` is expected fits as Mojo types it: the
comparison converts it, and its constraint fails when the call is
instantiated.
:::

:::readable MojoGrimoire.Check.nestedTest MojoGrimoire.Check.lackingTy
*Rule: the operands of a test.* For $`\mathsf{and}` and
$`\mathsf{or}`, the misfit needs of an operand only whether its form
gives a type that lacks `__bool__`, such as a struct without it, an
array or `None` (`lackingTy`): a nested test gives one only when both of
its operands give it, so its operand that is no test is asked first, and
when that gives none, the form of the whole nested test is not computed,
which keeps the check of a chain of tests linear in its length.
:::

:::readable MojoGrimoire.Check.literalTy MojoGrimoire.Check.holdsLiteral MojoGrimoire.Check.operandFit MojoGrimoire.Check.fitTy MojoGrimoire.Check.operandMisfit MojoGrimoire.Check.byRef
*Rule: operands of a comparison of arrays or lists.* The misfit of a
binary operator is found from its operands' forms before they are read
(`operandTy`).
Any operator but a comparison is checked without conversion, and
$`\mathsf{and}` and $`\mathsf{or}` ask of their operands only what
`lackingTy` gives. A literal on the right of a comparison is converted to
the type of the left operand, and one on the left to the type of the
right operand unless that is a literal too; a literal that fits takes
that type (`operandFit`, `fitTy`). A literal
that already has a type of its own, such as $`\mathsf{List}[u]()`, is not
converted: it is an operand of that type. A literal on the right that
does not fit is a type mismatch, before the operands are read; so is one
on the left that has no type of its own, whose elements give it one,
that does not fit. A literal on the left
that does not fit keeps its own type, and the right operand is then
converted to it; one with no type at all is left to the checks that
follow. A comparison that is checked without conversion
(`keepsBefore`) takes them, also when it is asked whether its right
operand is passed by reference. A literal whose fit is unknown gives no type, and is
left to the checks that follow, as without conversion. A $`\mathsf{Bool}` on
the left of an empty literal with no type is a type mismatch, with
conversion and without (`boolLiteralMisfit`). A literal of a number on
the left gives no type, so that its overloads report a comparison with
an array or a list (`noMatchingMethod`). An operand compared as an array
or a list is passed by reference, as the comparisons of `Array` and
`List` take a `read` argument: a place, or a call that returns a
reference, is read, uncopied; but not beside a literal whose fit is
unknown and which inference did not give the operand's type, beside a
list, or an array when that literal holds a literal.
:::

:::readable MojoGrimoire.Check.literalPlaces MojoGrimoire.Check.placesOf MojoGrimoire.Check.heldCopy MojoGrimoire.Check.emptyList MojoGrimoire.Check.keepsBefore MojoGrimoire.Check.Before.holdsLiteral MojoGrimoire.Check.Before.convertsLiteral MojoGrimoire.Check.Before.operandMisfit MojoGrimoire.Check.Before.byRef MojoGrimoire.Check.Before.rightParam
*Rule: comparisons that are checked without conversion.* A
literal holds the places that are its elements, at any depth. An empty
literal built by `List[u]()` has the type `List[u]`, and a comparison
asks whether the other operand is one only when it builds a literal
that holds a place whose value is not implicitly copyable (`emptyList`).
A comparison of which either operand is such a literal is checked
without conversion, but where its fit to the other operand's type
decides its order.
Such a literal on the left that fits the type of a right operand that is
no literal, or is `List[u]()`, is converted, and the place is copied as
its elements are built. One on the right that does not fit the type of
a left operand that holds no such place is a type mismatch, found before
its elements are built. Without conversion, a comparison with a literal that Mojo
converts, one that holds a literal with types not known to be the same,
or one with no type of its own beside a list, found no misfit from the
forms of its operands, passed neither by reference, and checked only a
literal on the right of $`==` or $`!=` of a list as the argument `other`
of the list's type. A $`\mathsf{Bool}` compared with an empty literal is
a type mismatch there too (`boolLiteralMisfit`).
:::

:::readable MojoGrimoire.Check.rightParam MojoGrimoire.Check.rightParamOf
*Rule: a right operand checked as an argument.* When the left operand of
a binary operator other than $`\mathsf{and}` and $`\mathsf{or}` is an
integer literal, the right one is the argument `rhs`, an
$`\mathsf{Int}`, of a method with several overloads, whose misfit is
`noMatchingMethod`. When the left operand's comparison converts a
literal to its type $`t` (`convertsTo`), and the right operand is a
literal that inference typed $`t`, the literal is the argument `other`
of the method, of type $`t`, converted to it as a call's argument is: an element of another type is a type mismatch, and an
inner literal where an $`\mathsf{Int}` is expected follows the rules of
such literals. A comparison that is checked without conversion
(`keepsBefore`) checks its right operand by `Before.rightParam` instead,
and which of the two applies is decided before the left operand is read
(`rightParamOf`).
:::

:::readable MojoGrimoire.Check.methodBinaryTy
*Rule: the result of a binary operator, once its operands are checked.*
A method that an operand's type lacks is `missingMethod`, and a
comparison of arrays or lists that does not fit is its misfit, found
again from the checked types; otherwise such a comparison gives a
$`\mathsf{Bool}`, and any other operator's result is `binaryTy`'s, so
$`\mathsf{and}` and $`\mathsf{or}` on operands of the same struct type, or two $`\mathsf{Int}`s or two lists, give the operand
that decides, of that type: each place operand was copied, implicitly.
:::

:::readable MojoGrimoire.Check.rejectSliceReceiver
*Rule: a slice of a value that takes none.* A value whose type has no
getter for a slice is rejected once the parts of the slice are typed. An
array has other getters, so the error is `noMatchingMethod` of
`__getitem__`; any other value takes no slice, and the error is
`notAList`.
:::

:::readable MojoGrimoire.Check.calledMethodSig
*Rule: a called field.* A method call $`p.m(e^*)` has the signature of
the method $`m` of its receiver's type (`methodSig`). When the type has
no such method but a field $`m`, the call is one of the field: when the
field's type has no `__call__`, it is `missingMethod` of that type and
`__call__`, once the arguments are typed, since Mojo finds the
field and types them before it looks up `__call__`. A call that no
method of the name fits is `noMatchingMethod`, and one that two fit
equally well `ambiguousCall`, once the arguments are typed too. A slice of an array
for which there is no getter is `noMatchingMethod` of `__getitem__`, and a
slice of any other value with no getter `notAList`
(`rejectSliceReceiver`). Otherwise the error of `methodSig` stands. A field whose struct type declares
`__call__` never reaches this rule: inference makes the call one of the
method, on the place $`p.m`.
:::

```pins
MojoGrimoire.Check.binaryMisfit 6923297633895849814

MojoGrimoire.Check.convertsTo 7698839241499995936

MojoGrimoire.Check.literalFits 4200090757004095702

MojoGrimoire.Check.elemsFit 3247666015039114751

MojoGrimoire.Check.nestedTest 9330009612700664873

MojoGrimoire.Check.lackingTy 7031919762825704802

MojoGrimoire.Check.literalTy 13355875252606435368

MojoGrimoire.Check.holdsLiteral 8365593006121526562

MojoGrimoire.Check.operandFit 16598407430600936213

MojoGrimoire.Check.fitTy 10411612434990089336

MojoGrimoire.Check.operandMisfit 4636727076041209741

MojoGrimoire.Check.byRef 16182507952385304251

MojoGrimoire.Check.literalPlaces 1769792469380243856

MojoGrimoire.Check.placesOf 9578347882953329643

MojoGrimoire.Check.heldCopy 824540636756119397

MojoGrimoire.Check.emptyList 16836185474439324966

MojoGrimoire.Check.keepsBefore 1502814500722008764

MojoGrimoire.Check.Before.holdsLiteral 18059259958717026018

MojoGrimoire.Check.Before.convertsLiteral 16546942135790701583

MojoGrimoire.Check.Before.operandMisfit 15014872369615383788

MojoGrimoire.Check.Before.byRef 4261525148402296500

MojoGrimoire.Check.Before.rightParam 6592623865021492495

MojoGrimoire.Check.rightParam 13346750587532084257

MojoGrimoire.Check.rightParamOf 7886158151512438097

MojoGrimoire.Check.methodBinaryTy 10037846033912567083

MojoGrimoire.Check.calledMethodSig 16154046402252087218

MojoGrimoire.Check.rejectSliceReceiver 18326045206458079509
```
