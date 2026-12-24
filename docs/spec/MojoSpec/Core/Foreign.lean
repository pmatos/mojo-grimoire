import VersoManual
import MojoGrimoire.Core.Foreign
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "C functions: readable blocks" =>

:::moduleDocs
:::

A program can call a function that is written in C and that no file of the
program declares. It names the function by a text and says which type the
result has. The arguments say the rest.

:::readable MojoGrimoire.Core.externalCall MojoGrimoire.Core.foreignPrefix MojoGrimoire.Core.foreignName MojoGrimoire.Core.foreignFunction? MojoGrimoire.Core.foreignCallee?
*Definition: a C function.* `external_call["labs", Int](n)` calls the C
function `labs`. In the program that runs, a C function is a function value
like any other. Its name starts with a mark, so that no name of the program is
the same.
:::

:::readable MojoGrimoire.Core.foreignTypes MojoGrimoire.Core.foreignImport? MojoGrimoire.Core.CtConst.isForeign
*Definition: what `std.ffi` declares.* A file imports `external_call` and the
names of C's types from `std.ffi`. Each of these types is a number type of Mojo
under another name, so `c_int` is `Int32` itself, in every place where a type
can stand. An imported name is a constant of the file. So nothing can assign to
it, and no declaration of the file can have the same name.
:::

:::readable MojoGrimoire.Core.ForeignKind MojoGrimoire.Core.NumTy.foreignKind?
*Definition: the kinds of what passes.* A number passes as a kind. Numbers of
64 bits are of one kind whether they have a sign or not, and so are those of 32
bits. `Int16`, `UInt16`, `Int8` and `UInt8` are a kind each. `Bool`, `Float64` and
`Float32` are one kind each. A function passes its address, which is a kind
too.
:::

:::readable MojoGrimoire.Core.foreignText MojoGrimoire.Core.foreignChar MojoGrimoire.Core.foreignTexts MojoGrimoire.Core.isForeignText
*Definition: texts for C.* A text for a C function is a pointer to bytes that
end at a zero byte. A program can get the pointer to its characters, and in the
subset nothing else.
:::

:::readable MojoGrimoire.Core.foreignParts MojoGrimoire.Core.foreignKinds
*Definition: the kinds of a value.* A struct, a tuple or an array passes its
bytes, eight at a time. So a struct with two fields of type `Int` passes the
same as two arguments of type `Int`, and one with a single `Int` the same as an
`Int`. Only values of at most two such parts are in the subset, each of them a
number of 64 bits or an address, and those that hold one number of 32 bits.
`None` passes nothing. Every pointer and every function passes an address.
:::

```pins
MojoGrimoire.Core.foreignKinds 2821807366956193813

MojoGrimoire.Core.foreignParts 11921570757887110878

MojoGrimoire.Core.NumTy.foreignKind? 842554825635860256

MojoGrimoire.Core.ForeignKind 13575397087814213143

MojoGrimoire.Core.CtConst.isForeign 10975867817117595495

MojoGrimoire.Core.foreignImport? 9011053789491834540

MojoGrimoire.Core.foreignTypes 9707018926982429438

MojoGrimoire.Core.foreignCallee? 17090329050982799984

MojoGrimoire.Core.foreignFunction? 9268030179632370232

MojoGrimoire.Core.foreignName 11125576005798362994

MojoGrimoire.Core.foreignPrefix 4479682188686739661

MojoGrimoire.Core.externalCall 6994338519768653307

MojoGrimoire.Core.foreignText 15603246774918440420

MojoGrimoire.Core.foreignChar 333278508917420831

MojoGrimoire.Core.foreignTexts 12340752537315103669

MojoGrimoire.Core.isForeignText 8001394301301492327
```
