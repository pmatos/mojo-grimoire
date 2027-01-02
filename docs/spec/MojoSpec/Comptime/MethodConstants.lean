import VersoManual
import MojoGrimoire.Comptime.MethodConstants
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Methods as constants: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.functionOfMethod MojoGrimoire.Comptime.methodConstant?
*Rule: a method as a constant.* In `comptime h = S.me`, in `apply[S.me]()` and in a call `apply(S.me)`
where a function type bounds the type parameter, `S.me` is the function that calls the method `me` with
its arguments, the first the receiver. It has the parameters of the method, `self` with its convention, so a method with
`mut self` fits `def(mut s: S) thin -> Int`. It must be the only method of its name and
have no parameters in brackets. A method that returns a reference is not covered, nor one whose
`abi(…)` names a value that is computed.
:::

:::readable MojoGrimoire.Comptime.openMethods? MojoGrimoire.Comptime.methodApplied? MojoGrimoire.Comptime.openMethodError? MojoGrimoire.Comptime.rejectOpenMethod
*Rule: a method with parameters as a value.* After its type and with values for all its parameters, such a
method is a function like any other, in the running program and as a constant:
```
struct A(Movable):
    var a: Int

    def __init__(out self):
        self.a = 1

    @staticmethod
    def times[n: Int](x: Int) -> Int:
        return n * x

    def plus[n: Int](self, x: Int) -> Int:
        return self.a + n * x

def main():
    var f = A.times[4]
    print(f(2))            # 8
    var g = A.plus[3]
    print(g(A(), 2))       # 7
```
Brackets that say nothing of a `*Ts` after a parameter with a default value are a `typeMismatch`.
Of several methods of the name, it is the first that takes the brackets. Without brackets, or with too few values,
it is `arityMismatch`, and `ambiguousCall` when several have the name. After a value, `a.times[4]` is
`unsupportedBoundMethod`, and after a type that lacks its own parameters it is `arityMismatch`. A
constant that is such a method without its brackets, `comptime w = A.times`, is not covered.
:::

:::readable MojoGrimoire.Comptime.uncalledReference?
*Rule: a method of a value that is not called.* Such a method is a name without a value, whether it or its struct
has parameters or not. For `x.m` and `x.m[2]` the error depends on where the name stands: `unsupportedBoundMethod` for
the value of a variable or an element of a list, `typeMismatch` for an argument, and `noMatchingMethod` for the
right operand of `1 + x.m`. One of several methods without its brackets is `ambiguousCall` where the only one is
`unsupportedBoundMethod`. `x.m = e` is `immutablePlace` before the errors of `e`, and `x.m^` is
`transferFromElement`. Brackets after a method that takes none are `arityMismatch`, and those that leave out `*Ts` after a
parameter with a default value are `typeMismatch` (`rejectLeftPack`). An unknown name in the brackets
comes before all these.
:::

```pins
MojoGrimoire.Comptime.methodConstant? 7712534907522687103

MojoGrimoire.Comptime.functionOfMethod 7260168980731716200

MojoGrimoire.Comptime.openMethods? 1347209909285743864

MojoGrimoire.Comptime.methodApplied? 4292600318890776363

MojoGrimoire.Comptime.openMethodError? 5626293688869419652

MojoGrimoire.Comptime.rejectOpenMethod 16737837087690108027

MojoGrimoire.Comptime.uncalledReference? 17988814896969261759
```
