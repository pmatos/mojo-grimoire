import VersoManual
import MojoGrimoire.Comptime.DefaultValues
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Default values: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.defaultValue MojoGrimoire.Comptime.memberSite MojoGrimoire.Comptime.copyDefaults MojoGrimoire.Comptime.namedByDefaults MojoGrimoire.Comptime.holdingFunctions
*Rule: the value of a default.* A default value is computed as a constant of the
type of its parameter, in the scope of its declaration: a parameter in brackets
and `Self` have the values that the call gives them. Naming a parameter of the
same function is `valueAsType`, and calling a function that raises is
`raisingCall`. A default value that calls its own function, directly or through
other default values, is `recursiveStruct`. These are errors of the declaration,
whether or not anything calls it. For `a: X = 5`, where the type `X` is a
parameter, whether `5` is an `X` is asked only of a call that leaves `a` out. The declaration
compares a value with a type that names a parameter, `a: Scalar[dtype] = Int8(3)` or `a: Scalar[Self.dtype] = Int8(3)`, only if the value is a literal in
brackets or braces. Such a literal for the type `X` itself is `noMatchingInit`, and the name of a function there is
`typeMismatch`. For
an argument of an open type, `x: P[3, _] = d`, the default value tells what is
open where no argument does, and it is a `typeMismatch` if it has another type than
the call needs. The default value that a trait's method gives a parameter whose type is a parameter `F` in brackets has a type of its own, which tells `F`. The levels that decorators compute (`namedLevels`) are found at the same place.
What a default value needs is a part of its declaration, after the type of its
parameter. The body of a function that a `lambda` in it makes is checked with it. For a parameter of the type `StringSpan[_]`, whose origin each call gives, the default is a view of a text
that the program holds from its start.
:::

:::readable MojoGrimoire.Comptime.refuseCaptures
*Rule: a `lambda` in a default value captures nothing.* A list of captures that names something is `typeMismatch`. Without
one, an argument of the function in the body is `valueAsType`, and a variable that surrounds the function is
`notCaptured`. A type that is still left out is `invalidType`.
:::

:::readable MojoGrimoire.Comptime.markedOrigin
*Definition: constants in an origin.* A constant or a parameter in brackets that the origin of a
reference names is known there, but it has no place (`MojoGrimoire.Check.originNameError`). The
program that runs has no such names, so the origin keeps them with a mark.
:::

:::readable MojoGrimoire.Comptime.withSelfTy MojoGrimoire.Comptime.withSelf MojoGrimoire.Comptime.ofSelf MojoGrimoire.Comptime.selfName MojoGrimoire.Comptime.calledIn MojoGrimoire.Comptime.copyDecorators MojoGrimoire.Comptime.copyMarkers MojoGrimoire.Comptime.State.siteKey
*Convention: the scope of a declaration's copy.* A method with values for its parameters keeps the meaning that `Self` has in the
struct, with its origins, the name that calls use for it, and the extensions that the method itself sees.
:::

:::readable MojoGrimoire.Comptime.stub MojoGrimoire.Comptime.signature
*Definition: a signature.* The types of a signature are read one after the
other: that of a parameter may ask for the type of one before it, `type_of(a)`.
The claims of the declaration are known to hold there (`signatureFacts`). A parameter of the type `StringLiteral`
receives the text of its literal, a `StaticString`. The signature of a function that is given closures has a parameter
for each variable that they refer to.
:::

```pins
MojoGrimoire.Comptime.defaultValue 12357676711832356411

MojoGrimoire.Comptime.copyDefaults 887843685073061790

MojoGrimoire.Comptime.namedByDefaults 902360849212135256

MojoGrimoire.Comptime.stub 12957362170358584090

MojoGrimoire.Comptime.signature 4654701159532102078

MojoGrimoire.Comptime.memberSite 16428253076119984982

MojoGrimoire.Comptime.markedOrigin 195387559773020874

MojoGrimoire.Comptime.copyMarkers 14305778863628699540

MojoGrimoire.Comptime.withSelf 12159366886742609444

MojoGrimoire.Comptime.refuseCaptures 17800946712226221821

MojoGrimoire.Comptime.holdingFunctions 16314360115093512918

MojoGrimoire.Comptime.ofSelf 8520759711188392349

MojoGrimoire.Comptime.selfName 6851403333555694376

MojoGrimoire.Comptime.calledIn 6153644773318804488

MojoGrimoire.Comptime.copyDecorators 3342423236388144127

MojoGrimoire.Comptime.State.siteKey 13930975208833930366
MojoGrimoire.Comptime.withSelfTy 5157732180873622497
```
