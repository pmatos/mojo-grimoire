import VersoManual
import MojoGrimoire.Comptime.Signatures
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Signatures that need others: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.declareOwn
*Rule: the members of a struct.* A method or an initializer that repeats an earlier one of its struct is `duplicate`, and so is a
parameter in brackets with the name of one of the struct. One of an extension repeats only those of the same extension,
and may name its parameters as it likes.
:::

:::readable MojoGrimoire.Comptime.ofSelf MojoGrimoire.Comptime.signatureOf MojoGrimoire.Comptime.atTurn MojoGrimoire.Comptime.placeSignature MojoGrimoire.Comptime.Own.unread
*Definition: the signature of a declaration.* The types in it are read in the scope of the parameters in brackets, where
the claims of the declaration and of its struct hold, and `Self` is the struct. A method of an extension does not know the
claims of the struct. A signature sees the extensions that are known where it stands, also when something above it needs it.
:::

:::readable MojoGrimoire.Comptime.Own.isPlain MojoGrimoire.Comptime.wait MojoGrimoire.Comptime.endWait MojoGrimoire.Comptime.State.withUnread MojoGrimoire.Comptime.readUnread MojoGrimoire.Comptime.retryUnread MojoGrimoire.Comptime.readImplied MojoGrimoire.Comptime.readNeeded MojoGrimoire.Comptime.readRest
*Rule: signatures that need one another.* A signature may ask for the type of a call, and the function or the method
that it calls may be declared anywhere in the file, with a signature that asks for a type in turn:
```
struct Out:
    var h: In
    def get(self) -> type_of(self.h.num()):
        return self.h.num()

struct In:
    var n: Int
    def num(self) -> type_of(self.n):
        return self.n
```
So the signature of `num` is read before that of `get`. In the same way the value of a constant in a signature or in
the type of a field needs the signatures of what it calls:
```
def total(b: Buf[N]) -> Int:
    return b.size()

comptime N = next(2)

def next(n: Int) -> type_of(n):
    return n + 1
```
Each signature is read when something first needs it, and at the latest in its turn. An expression also needs the
methods that the language calls without their names, such as `__call__` for `Adder(2)(3)`, `__bool__` for a condition
and `__lt__` for `max(a, b)`. Two signatures that need each other, or
one that needs itself, are `recursiveStruct`.
:::

```pins
MojoGrimoire.Comptime.declareOwn 3819998979845559866

MojoGrimoire.Comptime.atTurn 892651727304730939

MojoGrimoire.Comptime.ofSelf 15603950377487511782

MojoGrimoire.Comptime.Own.unread 6608048731296493757

MojoGrimoire.Comptime.Own.isPlain 7538582858783812861

MojoGrimoire.Comptime.endWait 14400753521464106272

MojoGrimoire.Comptime.wait 7455825258243814517

MojoGrimoire.Comptime.signatureOf 16814432073798846541

MojoGrimoire.Comptime.placeSignature 12637403781646254826

MojoGrimoire.Comptime.State.withUnread 6981180090267486571

MojoGrimoire.Comptime.readUnread 6039798865510592601

MojoGrimoire.Comptime.retryUnread 9654828972520984532

MojoGrimoire.Comptime.readNeeded 10790396752848404490

MojoGrimoire.Comptime.readImplied 8393352537506399334

MojoGrimoire.Comptime.readRest 8079763167267031769
```
