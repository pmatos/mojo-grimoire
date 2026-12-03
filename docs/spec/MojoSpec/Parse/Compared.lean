import VersoManual
import MojoGrimoire.Parse.Compared
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Compared`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Expected types of literals: readable blocks" =>

:::moduleDocs (fingerprint := "4970093873927159190")
:::

The types that inference expects of literals, and of a literal compared
with an array or a list (#166, #185).

A literal compared with an array or a list is converted to that operand's
type, as the checker's `MojoGrimoire.Check.literalFits` decides from the
forms of its elements. Inference infers the literal once, with no type
expected, so that an operator or a call of a struct in it is a call of
the method it calls, and finds the fit from the forms of what results,
as the checker finds it from the same forms (`TyEnv.leafTy`). A literal
that fits then takes that type: inference gives each literal in it the
type expected of it (`TyEnv.retype`), as it would have, had it expected
that type from the start, without inferring the rest of it again.
A comparison with a literal that holds a place whose value is not
implicitly copyable keeps the expectations it had before #166
(`TyEnv.heldCopy`), as the checker keeps its checks, unless its fit
decides its order (#338).

:::readable MojoGrimoire.Parse.openLiteralTy MojoGrimoire.Parse.elemExpected (fingerprint := "17740833371835876722")
*Definition: expected types.* A literal expected to have a list type or an
array type has that type, which the checker compares with its elements;
otherwise its elements decide. Its elements are expected to have its
element type.
:::

:::readable MojoGrimoire.Parse.foldable (fingerprint := "6396045654190727511")
*Definition: a literal that stays.* An expression made only of literals,
negations, `not` and binary operators, or of a literal
$`[e]_{\mathsf{Int}}` of one, reads no place and calls nothing. A literal
$`[e]` of type $`\mathsf{Int}` that holds one stays a literal, so that the
checker does not compute an index from it, as Mojo does not (#103).
:::

:::readable MojoGrimoire.Parse.TyEnv.leafTy MojoGrimoire.Parse.TyEnv.literalFit MojoGrimoire.Parse.TyEnv.heldCopy MojoGrimoire.Parse.converts (fingerprint := "5327246285910494339")
*Rule: the fit of a compared literal.* The literal is inferred once with
no type expected, so that an operator or a call of a struct in it is a
call of the method it calls. An element of it then has the type its form
gives, as the checker's `operandTy` gives it: a literal's constant, a
place's declared type, the result of a call or a method call that the
program declares, and a built-in operator's result, the type of two
operands of $`\mathsf{and}` or $`\mathsf{or}` that have the same tested
type (`MojoGrimoire.Check.testedSame`, #187); a literal, a call of
a name that a variable hides, and a call the program does not declare,
but `len`, have none. From these, a literal fits the type of the operand
it is compared with or not, as the checker decides it
(`MojoGrimoire.Check.literalFits`), when the comparison converts a
literal to it, on the left only when the comparison conforms
(`MojoGrimoire.Check.convertsTo`). A comparison with a literal that
holds a place whose value is not implicitly copyable, as the checker's
`MojoGrimoire.Check.heldCopy` finds it, keeps the expectations it had
before #166, unless its fit decides its order, as the checker's
`MojoGrimoire.Check.keepsBefore` decides it (#338).
:::

:::readable MojoGrimoire.Parse.TyEnv.retype MojoGrimoire.Parse.TyEnv.retypeList MojoGrimoire.Parse.TyEnv.compared (fingerprint := "13316719518305582439")
*Rule: a compared literal's type.* A literal that fits the type $`t` of
the operand it is compared with takes $`t`, and so does one on the right
of $`==` or $`!=` of a list whose fit is not known (#185). Inference does
not infer it again: it gives each literal in it the type expected of it,
as the rules of literals say, and the elements that are no literals stay
as inferred, since no type is expected of them. Otherwise the literal
keeps what inference gave it with no type expected (#166).
:::
