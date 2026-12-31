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

:::readable MojoGrimoire.Core.externalCall MojoGrimoire.Core.foreignPrefix MojoGrimoire.Core.foreignName MojoGrimoire.Core.foreignFunction? MojoGrimoire.Core.foreignFixed? MojoGrimoire.Core.foreignCallee? MojoGrimoire.Core.addressedFunction MojoGrimoire.Core.openedFunction MojoGrimoire.Core.isOpenedFunction
*Definition: a C function.* `external_call["labs", Int](n)` calls the C
function `labs`. In the program that runs, a C function is a function value
like any other. Its name starts with a mark, so that no name of the program is
the same. A call of a function such as `printf`, which takes any number of
arguments, may say with `num_fixed_args` how many come before those. That number
is a part of the name. A function that the program finds while it runs has no name here: the call has its address as
the first argument. `OwnedDLHandle` gives such functions, of the type `_DLCallable[R, o]`,
also in a program that has a `_DLCallable` of its own.
:::

:::readable MojoGrimoire.Core.foreignTypes MojoGrimoire.Core.foreignImport? MojoGrimoire.Core.CtConst.isForeign
*Definition: what `std.ffi` declares.* A file imports `external_call` and the
names of C's types from `std.ffi`. Most of these types are number types of Mojo
under another name, so `c_int` is `Int32` itself, in every place where a type
can stand. But `c_char`, `c_long`, `c_ulong`, `c_long_long` and `c_ulong_long` are types of
their own: a `c_long` has the values of an `Int64`, and becomes one only by a conversion,
`Int64(x)`. Two functions with the same name may take a `c_long` and an `Int64`. A question
that is answered when the program is compiled, such as `T == Int64`, does not tell the two
apart, and neither does a C function. An imported name is a constant of the file. So nothing can assign to
it, and no declaration of the file can have the same name.
:::

:::readable MojoGrimoire.Core.ForeignKind MojoGrimoire.Core.NumTy.foreignKind?
*Definition: the kinds of what passes.* A number passes as a kind. Numbers of
64 bits are of one kind whether they have a sign or not, and so are those of 32
bits. `Int16`, `UInt16`, `Int8` and `UInt8` are a kind each. `Bool`, `Float64` and
`Float32` are one kind each. A function passes its address, which is a kind
too. The last byte or the last two bytes of a struct are of a kind that no number has.
What crosses in memory is of a kind of its own for each type. The last kind, `rest`, is that of no value. It ends the kinds of a call that
names only its fixed arguments.
:::

:::readable MojoGrimoire.Core.foreignText MojoGrimoire.Core.foreignTextName MojoGrimoire.Core.foreignChar MojoGrimoire.Core.isForeignText
*Definition: texts for C.* A text for a C function is a pointer to bytes that
end at a zero byte. Its type is `CStringSpan[o]`, where `o` is the origin of the
bytes.
:::

:::readable MojoGrimoire.Core.opaqueNames
*Definition: pointers to what no type says.* `OpaquePointer[o]` of `std.memory` is
a pointer to `NoneType` with the origin `o`. A pointer of the type
`MutOpaquePointer` may write, and one of the type `ImmOpaquePointer` only reads.
:::

:::readable MojoGrimoire.Core.errorNames
*Definition: the last error.* `std.ffi` also has the type `ErrNo` of the number
of an error, and the functions `get_errno` and `set_errno`.
:::

:::readable MojoGrimoire.Core.heldPointer? MojoGrimoire.Core.holdsAddress
*Definition: an optional pointer.* An `Optional` of a pointer or of a text for C is
one address, which is 0 when it holds nothing. Its type is known by the pointer that the struct
holds, or by its name where the struct is not made yet.
:::

```pins
MojoGrimoire.Core.NumTy.foreignKind? 14689509587959603991

MojoGrimoire.Core.ForeignKind 5443317293671407726

MojoGrimoire.Core.CtConst.isForeign 10975867817117595495

MojoGrimoire.Core.foreignImport? 13393109852782636125

MojoGrimoire.Core.foreignTypes 14077665146730720756

MojoGrimoire.Core.foreignCallee? 17090329050982799984

MojoGrimoire.Core.foreignFunction? 191118303285635318

MojoGrimoire.Core.foreignName 5177546945376178776

MojoGrimoire.Core.foreignPrefix 4479682188686739661

MojoGrimoire.Core.externalCall 6994338519768653307

MojoGrimoire.Core.foreignFixed? 2094876392657229813

MojoGrimoire.Core.foreignText 15603246774918440420

MojoGrimoire.Core.foreignTextName 13667341073771109459

MojoGrimoire.Core.foreignChar 2255368297602071254

MojoGrimoire.Core.isForeignText 8001394301301492327

MojoGrimoire.Core.errorNames 17815545182133665246

MojoGrimoire.Core.heldPointer? 15777374515041235628

MojoGrimoire.Core.opaqueNames 981878534595254412

MojoGrimoire.Core.holdsAddress 7209340838870418249

MojoGrimoire.Core.addressedFunction 3119633051523629746

MojoGrimoire.Core.openedFunction 13758868545644172774

MojoGrimoire.Core.isOpenedFunction 4363251115731468197
```
