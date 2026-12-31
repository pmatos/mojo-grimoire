import VersoManual
import MojoGrimoire.Comptime.TypeOf
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The type of an expression: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.outputTy? MojoGrimoire.Comptime.typeOfOperands MojoGrimoire.Comptime.typeOfValue? MojoGrimoire.Comptime.typeOfMeaning MojoGrimoire.Comptime.literalPlace? MojoGrimoire.Comptime.boundMethod? MojoGrimoire.Comptime.namedFunction?
*Rule: `type_of(e)`.* It is the type that `e` has where it stands. `e` does not
run, so it prints nothing and changes nothing, and it is not a use: a variable
in it needs no value, and may have been moved away. In a signature, `e` may name
the parameters before it. The type of a type, `type_of(Int)`, is one that no
value of the program has. `type_of(stdout)` is the type of the outputs and of the input
of the program. `type_of` takes one expression, or it is
`arityMismatch`, and a method that is not called is `unsupportedBoundMethod`. The type of a module is
none for a variable or a parameter: `valueAsType`. The type of a function is
known from its name alone, also when the function has parameters in brackets, and the
name of several functions of the library is `ambiguousCall`.
:::

:::readable MojoGrimoire.Comptime.viewWithOrigin
*Rule: the origin in the type of a view.* `type_of(Span(a))` is the type of a view of `a`, not of any list. So
`Stack[type_of(Span(a))]()` is a stack of views of `a`, and to change it by a method that is given another
view through which `a` can change is `argumentExclusivity`.
:::

:::readable MojoGrimoire.Comptime.unreadError MojoGrimoire.Comptime.errorOf
*Rule: the errors of `e`.* `e` is checked as if it stood there alone: its names,
the types of its operands, and what it may do to the variables that it names. A struct whose declaration is not read in
full yet hides no error of `e`. Its error comes before those of
the value beside it, as in `var y: type_of(e) = v`. When it needs a function or a method whose own signature needs it, the error is
`recursiveStruct`.
:::

:::readable MojoGrimoire.Comptime.unreadResult MojoGrimoire.Comptime.asksInSignature MojoGrimoire.Comptime.unreadSignature MojoGrimoire.Comptime.readOnly MojoGrimoire.Comptime.readAsking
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
So the signature of `num` is read before that of `get`. A call chooses among all functions of its name, so
it needs the signatures of them all. Two signatures that need each other, or one that needs itself, are
`recursiveStruct`.
:::

:::readable MojoGrimoire.Comptime.placeTy MojoGrimoire.Comptime.fieldTypes?
*Definition: the type of a place.* A place has a type at compile time once each
type that it names is read. That of an argument of a declaration may name the
parameters of the declaration. `reflect[T].field_types()` gives the list of the
types of the fields of $`T`.
:::

```pins
MojoGrimoire.Comptime.namedFunction? 16409203121283448968

MojoGrimoire.Comptime.placeTy 37888587085247923

MojoGrimoire.Comptime.fieldTypes? 13501067356709359151

MojoGrimoire.Comptime.typeOfOperands 1055279082788786791

MojoGrimoire.Comptime.typeOfValue? 17490508911285184085

MojoGrimoire.Comptime.typeOfMeaning 18387911032366803933

MojoGrimoire.Comptime.boundMethod? 17599802744758107291

MojoGrimoire.Comptime.errorOf 938329411887006590

MojoGrimoire.Comptime.unreadResult 333365820076503200

MojoGrimoire.Comptime.asksInSignature 1968448946070072086

MojoGrimoire.Comptime.unreadSignature 4154768235989612811

MojoGrimoire.Comptime.readOnly 13149466314246572609

MojoGrimoire.Comptime.readAsking 18324818831205621366

MojoGrimoire.Comptime.unreadError 8476624893144142553

MojoGrimoire.Comptime.literalPlace? 3842519330983409748

MojoGrimoire.Comptime.outputTy? 14766449249548981074

MojoGrimoire.Comptime.viewWithOrigin 17672812222709520537
```
