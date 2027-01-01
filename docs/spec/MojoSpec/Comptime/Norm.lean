import VersoManual
import MojoGrimoire.Comptime.Norm
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Values that are not known: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.Poly MojoGrimoire.Comptime.Norm MojoGrimoire.Comptime.Poly.const MojoGrimoire.Comptime.Poly.const? MojoGrimoire.Comptime.Poly.text MojoGrimoire.Comptime.Norm.key MojoGrimoire.Comptime.Norm.int? MojoGrimoire.Comptime.Norm.truth? MojoGrimoire.Comptime.Norm.atom
*Definition: normal forms.* A parameter has no known value where its
declaration is checked, and yet some questions need an answer there: whether
`P[n + 1]` and `P[1 + n]` are one type, and whether a branch can be taken. The
answer comes from the normal form of a value. That of an integer is a
polynomial in the parameters, that of a condition is $`\mathsf{true}` or
$`\mathsf{false}` when it is known, and that of anything else is its text, in
which each part stands as its own normal form. Two values are the same when
their normal forms are equal.
:::

:::readable MojoGrimoire.Comptime.wrapTo MojoGrimoire.Comptime.joinKinds MojoGrimoire.Comptime.Poly.addTerm MojoGrimoire.Comptime.Poly.addScaled MojoGrimoire.Comptime.Poly.mul MojoGrimoire.Comptime.intOperation MojoGrimoire.Comptime.opText
*Definition: arithmetic on normal forms.* `+`, `-` and `*` on `Int` are
those of polynomials, whose coefficients wrap around as an `Int` does, and
`p << k` is a multiplication by $`2^k`, or 0 when $`k` is negative or not less than
the width. The bitwise operators are computed on
known numbers, are commutative, and keep `p` in `p | 0`, `p ^ 0`, `p & p` and
`p | p`. In a claim or in a type, `p / q` of two known numbers is cut towards
zero, unless $`q` is `0`: with `n` = 5, `n / 2` is `2`. Every other operation, `//`, `%` and `**` among them, is opaque: it
equals only the same operation on the same values. So `7 // 2` on `Int` is not
the same as `3`. On literals, which are exact, every operator is computed. A
number of a kind other than `Int` is computed when both operands are known, and
is opaque otherwise.
:::

:::readable MojoGrimoire.Comptime.intComparison MojoGrimoire.Comptime.floatComparison? MojoGrimoire.Comptime.floatOperation? MojoGrimoire.Comptime.binaryNorm MojoGrimoire.Comptime.unaryNorm MojoGrimoire.Comptime.convertedNorm MojoGrimoire.Comptime.sameNorm?
*Definition: comparisons and conversions of normal forms.* A comparison of
two known numbers is known, and so is `p == p`. That `p != p` or `p < p` does
not hold is not known. Float literals are computed and compared as exact
numbers. A literal that meets a value of a number type, in an operation or in a
conversion such as `UInt8(300)`, takes that type and wraps around in it. `not`
of a known condition is known.
:::

:::readable MojoGrimoire.Comptime.norm MojoGrimoire.Comptime.normKeys MojoGrimoire.Comptime.placeKey MojoGrimoire.Comptime.plainNorm
*Definition: the normal form of an expression.* Each operator is computed on
the normal forms of its operands. `a and b` is known when `a` is, and is then
$`\mathsf{false}` or `b`; `or` is likewise. `a if c else b` is known when `c`
is, or when `a` and `b` are the same. A call of a function is opaque, even when
all its arguments are known: `sq(3)` is not the same as `9`. In the condition
of an `if` or a `while` of the running program, `and`, `or` and a conditional
expression are never known.
:::

:::readable MojoGrimoire.Comptime.runsMethod
*Rule: an operation on a value of a struct.* The normal form of `0 * V(3)` says nothing of its value: the
method of the struct runs, whatever the other operand is.
:::

:::readable MojoGrimoire.Comptime.turnsIndex MojoGrimoire.Comptime.indexNorm
*Definition: the normal form of an index.* An index of `__mlir_type.index` and the `Int` that it is have
the same normal form, so two types with an index in brackets are one when their numbers are equal.
:::

```pins
MojoGrimoire.Comptime.Poly 7464321883041087968

MojoGrimoire.Comptime.Norm 11946446243642640714

MojoGrimoire.Comptime.Poly.const 15590743304717071997

MojoGrimoire.Comptime.Poly.const? 3494773821309291065

MojoGrimoire.Comptime.Poly.text 7536405606807254619

MojoGrimoire.Comptime.Norm.key 10427017203719797671

MojoGrimoire.Comptime.Norm.int? 8035499064572993455

MojoGrimoire.Comptime.Norm.truth? 9499251641354494957

MojoGrimoire.Comptime.Norm.atom 47482882162845318

MojoGrimoire.Comptime.wrapTo 3424988803891340227

MojoGrimoire.Comptime.joinKinds 17452546486701486621

MojoGrimoire.Comptime.Poly.addTerm 14830288731668781758

MojoGrimoire.Comptime.Poly.addScaled 16289930041621404724

MojoGrimoire.Comptime.Poly.mul 4129236042235969183

MojoGrimoire.Comptime.intOperation 15161430361702964469

MojoGrimoire.Comptime.opText 11941339844935782737

MojoGrimoire.Comptime.intComparison 2703396862237486068

MojoGrimoire.Comptime.floatComparison? 1851350203400312109

MojoGrimoire.Comptime.floatOperation? 18386456055172376252

MojoGrimoire.Comptime.binaryNorm 15620342836521715187

MojoGrimoire.Comptime.unaryNorm 3610633798557516440

MojoGrimoire.Comptime.convertedNorm 1587506330610889177

MojoGrimoire.Comptime.sameNorm? 12835591868148040827

MojoGrimoire.Comptime.norm 2527881055243636933

MojoGrimoire.Comptime.normKeys 3605983930924899472

MojoGrimoire.Comptime.placeKey 10743009398503215801

MojoGrimoire.Comptime.plainNorm 16193316977415424294

MojoGrimoire.Comptime.runsMethod 17119219991438713823

MojoGrimoire.Comptime.turnsIndex 9848765532673635072

MojoGrimoire.Comptime.indexNorm 17037835517674964010
```
