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
of the program, `BorrowedFileDescriptor[ImmStaticOrigin]`. `type_of` takes one expression, or it is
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
the types of its operands, and what it may do to the variables that it names. A struct whose signatures are not all
read, or whose parameters are not known, hides no error of `e`, and gives `e` none that it would not have once all is
read. The error of `e` comes before those of the value beside it, as in `var y: type_of(e) = v`.
:::

:::readable MojoGrimoire.Comptime.State.unreadUse MojoGrimoire.Comptime.State.unreadType? MojoGrimoire.Comptime.unreadValue?
*Rule: a use of a signature that has an error.* When `e`, or the value of a constant, needs a function or a method
whose signature has an error, that error is the one of `e` too. When that signature needs the one in which `e` stands, the error is
`recursiveStruct`.
:::

:::readable MojoGrimoire.Comptime.unreadMark MojoGrimoire.Comptime.unreadResult MojoGrimoire.Comptime.lacksSignature MojoGrimoire.Comptime.asksInSignature MojoGrimoire.Comptime.unreadSignature MojoGrimoire.Comptime.readOnly
*Definition: a declaration without its signature.* A signature that asks for the type of an expression, or that holds other
compile-time code, is read after its declaration is known. Until then the declaration has no parameters, and a result that no
type is. A call chooses among all functions of its name, so it needs the signatures of them all.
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

MojoGrimoire.Comptime.typeOfValue? 12913226312555325076

MojoGrimoire.Comptime.typeOfMeaning 18387911032366803933

MojoGrimoire.Comptime.boundMethod? 17599802744758107291

MojoGrimoire.Comptime.errorOf 14351862470751719003

MojoGrimoire.Comptime.unreadResult 374481001952810698

MojoGrimoire.Comptime.asksInSignature 1968448946070072086

MojoGrimoire.Comptime.unreadSignature 2891128914715270433

MojoGrimoire.Comptime.readOnly 6381863806434421776

MojoGrimoire.Comptime.unreadError 12425430373900509954

MojoGrimoire.Comptime.literalPlace? 3842519330983409748

MojoGrimoire.Comptime.outputTy? 16310027997943623142

MojoGrimoire.Comptime.viewWithOrigin 17672812222709520537

MojoGrimoire.Comptime.State.unreadUse 3242804104450105037

MojoGrimoire.Comptime.State.unreadType? 4821097665974662862

MojoGrimoire.Comptime.unreadValue? 3450306845233280206

MojoGrimoire.Comptime.unreadMark 1007584608021455067

MojoGrimoire.Comptime.lacksSignature 2395403208002791568
```
