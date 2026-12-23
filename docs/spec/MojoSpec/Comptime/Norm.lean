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
`p << k` is a multiplication by $`2^k`. The bitwise operators are computed on
known numbers, are commutative, and keep `p` in `p | 0`, `p ^ 0`, `p & p` and
`p | p`. Every other operation, `//`, `%` and `**` among them, is opaque: it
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

```pins

MojoGrimoire.Comptime.Poly 10941119269932741687

MojoGrimoire.Comptime.Norm 11946446243642640714

MojoGrimoire.Comptime.Poly.const 4144279231290249658

MojoGrimoire.Comptime.Poly.const? 8254633661634633754

MojoGrimoire.Comptime.Poly.text 2922475522732767832

MojoGrimoire.Comptime.Norm.key 4695401679885414848

MojoGrimoire.Comptime.Norm.int? 8547810975427748209

MojoGrimoire.Comptime.Norm.truth? 2542958754982399553

MojoGrimoire.Comptime.Norm.atom 13437990426439752604

MojoGrimoire.Comptime.wrapTo 8806158503430323443

MojoGrimoire.Comptime.joinKinds 365352435116488741

MojoGrimoire.Comptime.Poly.addTerm 13111750197415907590

MojoGrimoire.Comptime.Poly.addScaled 11878564101326012002

MojoGrimoire.Comptime.Poly.mul 10791212162835624380

MojoGrimoire.Comptime.intOperation 11789535655004422241

MojoGrimoire.Comptime.opText 2706250471670526901

MojoGrimoire.Comptime.intComparison 7299640429484400512

MojoGrimoire.Comptime.floatComparison? 13659540735308787788

MojoGrimoire.Comptime.floatOperation? 16717378410805744425

MojoGrimoire.Comptime.binaryNorm 12656550274310045631

MojoGrimoire.Comptime.unaryNorm 8078783899641348765

MojoGrimoire.Comptime.convertedNorm 13888169061159870514

MojoGrimoire.Comptime.sameNorm? 8271653114673195328

MojoGrimoire.Comptime.norm 12545385665521481864

MojoGrimoire.Comptime.normKeys 9617636413458042057

MojoGrimoire.Comptime.placeKey 8621919388274356782

MojoGrimoire.Comptime.plainNorm 785178415914904948
```
