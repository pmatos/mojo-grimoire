import VersoManual
import MojoGrimoire.Comptime.AskedInits
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Initializers that a trait asks for: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.AskedInit MojoGrimoire.Comptime.defaultableInit MojoGrimoire.Comptime.declaredInits MojoGrimoire.Comptime.askedInits
*Rule: what a trait asks for.* A body that creates an `X` may use the initializers that the traits of `X`
declare, and the one without arguments if one of them is `Defaultable`:

```
trait Sized:
    def __init__(out self, n: Int, scale: Int = 2): ...

def make[X: Sized & Movable]() -> X:
    return X(3)
```

`X(3)` stands for `X(3, 2)`, whatever default value the initializer of the struct has. Two traits that
ask for the same parameters ask for one initializer.
:::

:::readable MojoGrimoire.Comptime.AskedInit.formals MojoGrimoire.Comptime.witnessInit? MojoGrimoire.Comptime.AskedInit.call?
*Rule: the initializer that runs.* In a copy of the body, `X(3)` runs the initializer of the struct
whose parameters have the types that the trait gives. Its other initializers take no part. The
arguments bind to the parameters of the trait's declaration, by position or by name, and run in the
order of the text.
:::

:::readable MojoGrimoire.Comptime.askedConstruction?
*Rule: which one a call means.* The call is checked where the body is, before any type is known for `X`. When
the traits ask for several initializers, the one that fits the arguments best is chosen, and each copy of
the body keeps this choice.
:::

```pins
MojoGrimoire.Comptime.AskedInit 11743086720143265345

MojoGrimoire.Comptime.defaultableInit 13081799940592082997

MojoGrimoire.Comptime.declaredInits 10558271475681740174

MojoGrimoire.Comptime.askedInits 7059390128676920706

MojoGrimoire.Comptime.AskedInit.formals 11726121210846047748

MojoGrimoire.Comptime.witnessInit? 1071235917278455221

MojoGrimoire.Comptime.AskedInit.call? 8296564429770398868

MojoGrimoire.Comptime.askedConstruction? 1511804882648740077
```
