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

:::moduleDocs (fingerprint := "18165779184416040162")
:::

The comparisons of arrays and of lists, and the misfits of a binary
operator found from the types of its operands (#166, #185).

Two arrays compare with `<`, `<=`, `>`, `>=`, `==` and `!=`, which `Array`
declares, and two lists with `==` and `!=`, which `List` declares, when
they have the same type and their element type conforms to `Comparable`,
or for `==` and `!=` to `Equatable`: `Int`, `Bool`, arrays of them and,
for `==` and `!=`, lists of them (`seqCompare`). Each operand is passed
by reference, as these methods take a `read` argument: a place is read,
uncopied (`byRef`). Another type is a type mismatch, found from the
operands' types, as an `Int` or a `Bool` compared with an array or a list
is; an element type that does not conform, `None` or, to order them, a
list, is the compiler's "violated constraint", `violatedConstraint`,
found the same way. A list has no order: it lacks the methods
(`missingMethod`).

A literal operand is converted to the type of the other operand, element
by element, as a call converts its argument (#166, #185): a literal on
the right to the type of the left operand, and one on the left to the
type of the right operand, unless that is a literal too or its
comparison does not conform (`convertsTo`, `literalFits`, `operandFit`).
Inference gives a literal that fits that type, and the checker checks
one on the right against the parameter of the method (`rightParam`). One
that does not fit is a type mismatch, found before the operands are
read. A comparison with `List[u]()` keeps the checks it had before #166
(`keepsBefore`), and so does one with a literal that holds a place whose
value is not implicitly copyable, unless its fit decides its order
(#338): one on the left that fits a right operand that is no literal is
converted, and one on the right that does not fit is a type mismatch. A
literal on the left that holds an inner literal of another length than
one where an `Int` is expected is not converted: the order of SIMD's
failure and the reads waits for #338. An element type that holds a struct
waits for its conformances (#194), and a literal that would initialize a
`Bool` for #165: those comparisons keep the checks they had before #166.
A list of structs compared with an empty literal, `List[P]() == []`, is
a type mismatch where the compiler gives `violatedConstraint` (#194).
So is a `Bool` compared with one, in the type phase (`boolLiteralMisfit`).

:::readable MojoGrimoire.Check.seqCompare MojoGrimoire.Check.seqCompare.modelled MojoGrimoire.Check.seqCompare.conforms (fingerprint := "11022081997966745842")
*Definition: comparable arrays and lists.* Two arrays compare when their element type
conforms to `Comparable`, to order them, or to `Equatable`, for $`==`
and $`!=`; two lists compare with $`==` and $`!=` when their element
type conforms to `Equatable`. $`\mathsf{Int}`, $`\mathsf{Bool}` and
arrays of them conform, and lists of them to `Equatable`; `None` does
not. A list has no order: it lacks the methods, and does not conform to
`Comparable` as an element (#185). An element type that holds a struct,
itself or through lists and arrays, is not modelled yet, since its
conformances come with #194: the comparison is left to the rules of
other operators, which reject it, with a class that is not yet the
compiler's.
:::

:::readable MojoGrimoire.Check.seqMisfit (fingerprint := "11246379863837844341")
*Rule: the misfit of a comparison of arrays or lists.* When one operand
of a comparison is an array or a list that compares, an operand of
another type is a type mismatch, as the compiler cannot convert it: the
right one when the left is such a sequence, and the sequence when the
left is an $`\mathsf{Int}` or a $`\mathsf{Bool}`. Two sequences of the
same type whose element type does not conform are `violatedConstraint`
of their type and the operator's method (#166).
:::

:::readable MojoGrimoire.Check.binaryMisfit (fingerprint := "6923297633895849814")
*Rule: the misfit of a binary operator from its operands' types.* An
operator whose left operand's type lacks the operator's method is
`missingMethod` of that type and method; for $`\mathsf{and}` and
$`\mathsf{or}`, so is a right operand whose type lacks `__bool__`
(#176). Otherwise the misfit is that of a comparison of arrays or lists
(`seqMisfit`).
:::

:::readable MojoGrimoire.Check.convertsTo MojoGrimoire.Check.literalFits MojoGrimoire.Check.elemsFit (fingerprint := "7098524355349499935")
*Rule: a literal that fits the other operand's type.* A comparison
converts a literal operand to the type $`t` of its other operand when it
compares $`t` (`seqCompare`) and $`t` is an array, or a list compared by
$`==` or $`!=`, the methods a list has (#166). A literal on the left is
converted only when the comparison of $`t` also conforms: beside an
array of lists ordered, it keeps its own type. The literal fits $`t`
element by element, as a call converts its argument: an array of $`n`
elements of $`u` takes $`n` elements that each fit $`u`; a list of $`u`
any number of them; and $`\mathsf{Int}`, whose initializer from a literal
takes $`\mathsf{Int}`s (#103), any number of elements that fit
$`\mathsf{Int}`, their count checked later (#170). Any other element fits
only its own type, as the operand's form gives it, and so does a literal
that has a type, such as `List[u]()` or one that inference typed. A literal fits no
other type, except that whether one fits $`\mathsf{Bool}` is left to
#165: that fit, and the fit of an element whose type the form does not
give, is unknown, and so is the fit of a literal with an unknown element
and no element that does not fit. On the left, so is the fit of an
inner literal of another length than one where an $`\mathsf{Int}` is
expected: the order of SIMD's failure and the reads waits for #338, and
such a literal keeps the checks it had before #166.
Off the left, such an inner literal fits as the compiler types it, which
the type phase uses (`typedSimdLeft`).
:::

:::readable MojoGrimoire.Check.nestedTest MojoGrimoire.Check.lackingTy (fingerprint := "2639297017258400715")
*Rule: the operands of a test.* For $`\mathsf{and}` and
$`\mathsf{or}`, the misfit needs of an operand only whether its form
gives a type that lacks `__bool__`, such as a struct without it, an
array or `None` (`lackingTy`): a nested test gives one only when both of
its operands give it, so its operand that is no test is asked first, and
when that gives none, the form of the whole nested test is not computed,
which keeps the check of a chain of tests linear in its length.
:::

:::readable MojoGrimoire.Check.literalTy MojoGrimoire.Check.holdsLiteral MojoGrimoire.Check.operandFit MojoGrimoire.Check.fitTy MojoGrimoire.Check.operandMisfit MojoGrimoire.Check.byRef (fingerprint := "14476968993448093256")
*Rule: operands of a comparison of arrays or lists.* The misfit of a
binary operator is found from its operands' forms before they are read
(`operandTy`).
Any operator but a comparison keeps the checks it had before #166, and
$`\mathsf{and}` and $`\mathsf{or}` ask of their operands only what
`lackingTy` gives. A literal on the right of a comparison is converted to
the type of the left operand, and one on the left to the type of the
right operand unless that is a literal too; a literal that fits takes
that type (`operandFit`, `fitTy`). A literal on the right that does not
fit, or one on the left that does not fit and has a type of its own, is
a type mismatch, before the operands are read. A literal on the left
that does not fit keeps its own type, and the right operand is then
converted to it. A comparison that keeps the checks it had before #166
(`keepsBefore`) takes them, also when it is asked whether its right
operand is passed by reference. A literal whose fit is unknown gives no type, and is
left to the checks that follow, as before #166. A $`\mathsf{Bool}` on
the left of an empty literal with no type is a type mismatch, on this
path and the one before #166 (`boolLiteralMisfit`). An integer literal on
the left gives no type, so that its overloads report a comparison with
an array or a list (`noMatchingMethod`). An operand compared as an array
or a list is passed by reference, as the comparisons of `Array` and
`List` take a `read` argument: a place, or a call that returns a
reference, is read, uncopied; but not beside a literal whose fit is
unknown and which inference did not give the operand's type, beside a
list, or an array when that literal holds a literal.
:::

:::readable MojoGrimoire.Check.literalPlaces MojoGrimoire.Check.placesOf MojoGrimoire.Check.heldCopy MojoGrimoire.Check.emptyList MojoGrimoire.Check.keepsBefore MojoGrimoire.Check.Before.holdsLiteral MojoGrimoire.Check.Before.convertsLiteral MojoGrimoire.Check.Before.operandMisfit MojoGrimoire.Check.Before.byRef MojoGrimoire.Check.Before.rightParam (fingerprint := "9242857286872391607")
*Rule: comparisons that keep the checks they had before #166.* A
literal holds the places that are its elements, at any depth. A
comparison of which either operand is an empty list built by
`List[u]()`, which is no literal the compiler converts, keeps every
check it had before #166, and so does one of which either operand is a
literal that holds a place whose value is not implicitly copyable, but
where its fit to the other operand's type decides its order (#338).
Such a literal on the left that fits the type of a right operand that is
no literal is converted, and the place is copied as its elements are
built. One on the right that does not fit the type of a left operand
that holds no such place is a type mismatch, found before its elements
are built. Before #166, a comparison with a literal that the compiler
converts, one that holds a literal with types not known to be the same,
or one with no type of its own beside a list, found no misfit from the
forms of its operands, passed neither by reference, and checked only a
literal on the right of $`==` or $`!=` of a list as the argument `other`
of the list's type. A $`\mathsf{Bool}` compared with an empty literal is
a type mismatch there too (`boolLiteralMisfit`, #286).
:::

:::readable MojoGrimoire.Check.rightParam MojoGrimoire.Check.rightParamOf (fingerprint := "4211615316090333299")
*Rule: a right operand checked as an argument.* When the left operand of
a binary operator other than $`\mathsf{and}` and $`\mathsf{or}` is an
integer literal, the right one is the argument `rhs`, an
$`\mathsf{Int}`, of a method with several overloads, whose misfit is
`noMatchingMethod`. When the left operand's comparison converts a
literal to its type $`t` (`convertsTo`), and the right operand is a
literal that inference typed $`t`, the literal is the argument `other`
of the method, of type $`t`, converted to it as a call's argument is
(#166, #185): an element of another type is a type mismatch, and an
inner literal where an $`\mathsf{Int}` is expected follows the rules of
such literals. A comparison that keeps the checks it had before #166
(`keepsBefore`) checks its right operand by `Before.rightParam` instead,
and which of the two applies is decided before the left operand is read
(`rightParamOf`).
:::

:::readable MojoGrimoire.Check.methodBinaryTy (fingerprint := "10037846033912567083")
*Rule: the result of a binary operator, once its operands are checked.*
A method that an operand's type lacks is `missingMethod`, and a
comparison of arrays or lists that does not fit is its misfit, found
again from the checked types; otherwise such a comparison gives a
$`\mathsf{Bool}`, and any other operator's result is `binaryTy`'s, so
$`\mathsf{and}` and $`\mathsf{or}` on operands of the same struct type
(#191), or two $`\mathsf{Int}`s or two lists (#187), give the operand
that decides, of that type: each place operand was copied, implicitly.
:::
