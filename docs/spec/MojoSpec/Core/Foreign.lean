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

:::readable MojoGrimoire.Core.externalCall MojoGrimoire.Core.foreignPrefix MojoGrimoire.Core.foreignName MojoGrimoire.Core.foreignFunction? MojoGrimoire.Core.foreignFixed? MojoGrimoire.Core.foreignCallee?
*Definition: a C function.* `external_call["labs", Int](n)` calls the C
function `labs`. In the program that runs, a C function is a function value
like any other. Its name starts with a mark, so that no name of the program is
the same. A call of a function such as `printf`, which takes any number of
arguments, may say with `num_fixed_args` how many come before those. That number
is a part of the name.
:::

:::readable MojoGrimoire.Core.foreignTypes MojoGrimoire.Core.foreignImport? MojoGrimoire.Core.CtConst.isForeign
*Definition: what `std.ffi` declares.* A file imports `external_call` and the
names of C's types from `std.ffi`. Each of these types is a number type of Mojo
under another name, so `c_int` is `Int32` itself, in every place where a type
can stand. In Mojo `c_char`, `c_long`, `c_ulong`, `c_long_long` and `c_ulong_long` are types of
their own with the values of the number type, and the subset does not tell
them apart. An imported name is a constant of the file. So nothing can assign to
it, and no declaration of the file can have the same name.
:::

:::readable MojoGrimoire.Core.ForeignKind MojoGrimoire.Core.NumTy.foreignKind?
*Definition: the kinds of what passes.* A number passes as a kind. Numbers of
64 bits are of one kind whether they have a sign or not, and so are those of 32
bits. `Int16`, `UInt16`, `Int8` and `UInt8` are a kind each. `Bool`, `Float64` and
`Float32` are one kind each. A function passes its address, which is a kind
too. The last kind, `rest`, is that of no value. It ends the kinds of a call that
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

:::readable MojoGrimoire.Core.heldPointer? MojoGrimoire.Core.holdsAddress MojoGrimoire.Core.foreignParts MojoGrimoire.Core.foreignKinds
*Definition: the kinds of a value.* A struct, a tuple or an array passes its
bytes, eight at a time. So a struct with two fields of type `Int` passes the
same as two arguments of type `Int`, and one with a single `Int` the same as an
`Int`. Only values of at most two such parts are in the subset, each of them a
number of 64 bits or an address, and those that hold one number of 32 bits.
A result may also be two numbers of 32 bits.
`None` passes nothing. An `Optional` of a pointer passes the number of the address, as
an `Int` does, or 0 when it holds nothing (`holdsAddress` finds its type by name).
Every pointer and every function passes an address.
:::

```pins
MojoGrimoire.Core.foreignKinds 8907744133402490907

MojoGrimoire.Core.foreignParts 11951880731627837746

MojoGrimoire.Core.NumTy.foreignKind? 842554825635860256

MojoGrimoire.Core.ForeignKind 16294930968961659184

MojoGrimoire.Core.CtConst.isForeign 10975867817117595495

MojoGrimoire.Core.foreignImport? 13393109852782636125

MojoGrimoire.Core.foreignTypes 11673149103405806067

MojoGrimoire.Core.foreignCallee? 17090329050982799984

MojoGrimoire.Core.foreignFunction? 191118303285635318

MojoGrimoire.Core.foreignName 5177546945376178776

MojoGrimoire.Core.foreignPrefix 4479682188686739661

MojoGrimoire.Core.externalCall 6994338519768653307

MojoGrimoire.Core.foreignFixed? 2094876392657229813

MojoGrimoire.Core.foreignText 15603246774918440420

MojoGrimoire.Core.foreignTextName 13667341073771109459

MojoGrimoire.Core.foreignChar 13230142934194684667

MojoGrimoire.Core.isForeignText 8001394301301492327

MojoGrimoire.Core.errorNames 17815545182133665246

MojoGrimoire.Core.heldPointer? 13609413715878658954

MojoGrimoire.Core.opaqueNames 981878534595254412

MojoGrimoire.Core.holdsAddress 7209340838870418249
```
