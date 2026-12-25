import VersoManual
import MojoGrimoire.Core.Program
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.Program`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Functions, structs and programs: readable blocks" =>

:::moduleDocs
:::

The declarations of the core calculus: functions, structs and programs.

A struct declares its fields, whether its values can be copied, and its
lifecycle methods. Every struct can be moved: Mojo synthesizes a move
initializer for a struct that declares no conformance, and the core
calculus has no immovable struct. A struct may declare its own copy
and move initializers; Mojo synthesizes those it leaves out.

:::readable MojoGrimoire.Core.Param
*Definition: parameters.* A parameter $`c~x : t` has a convention $`c`, a
name $`x` and a type $`t`.
:::

:::readable MojoGrimoire.Core.Markers.written
*Definition: the markers of parameters.* The parameters after `*` take their
arguments only by name. So do those after `*xs`, which stands without another `*`.
:::

:::readable MojoGrimoire.Core.FunDecl MojoGrimoire.Core.FunDecl.error MojoGrimoire.Core.FunDecl.effect MojoGrimoire.Core.FunDecl.originNames
*Definition: functions.* A function
$`\mathsf{def}~f(c_1~x_1 : t_1, \dots, c_n~x_n : t_n) \to t : s^*` has a
name $`f`, parameters, a result type $`t` and a body $`s^*`. A function that
returns nothing has the result type $`\mathsf{None}`. A function may return
a reference instead of a value, Mojo's
$`\to \mathsf{ref}~[x_1, \dots, x_k]~t`: its origin names the parameters
whose values the reference may point into, or parts of them, as
$`\mathsf{ref}~[x_1.f]~t` does. An origin parameter in it names no parameter of
the function.

An instance method takes its receiver as its first input, conventionally
named $`\mathsf{self}`. An initializer starts with $`\mathsf{out}~\mathsf{self}`.
A function says whether it is declared $`\mathsf{raises}`, with the type of its
errors when it names one, or $`\mathsf{abi}(\text{"C"})` (`Raising`), and its type
as a value has the same effect.
:::

:::readable MojoGrimoire.Core.FunDecl.resultOut
*Definition: the result of an `out` parameter.* A function's result is
also given by an `out` parameter other than `self`. Its position does
not affect which input takes the receiver. The call returns the value
left in this location. `resultOut` is that
parameter, if there is one.
:::

:::readable MojoGrimoire.Core.Copying
*Definition: copying.* How the values of a struct can be copied:

```grammar MojoGrimoire.Core.Copying
\kappa
none      \mathsf{none}
explicit  \mathsf{Copyable}
implicit  \mathsf{ImplicitlyCopyable}
```

A value that is $`\mathsf{Copyable}` can be copied with
$`p.\mathsf{copy}()`, and one that is $`\mathsf{ImplicitlyCopyable}` also
wherever it is read as a value. Every struct can be moved: Mojo synthesizes
a move initializer for a struct that declares no conformance.
:::

:::readable MojoGrimoire.Core.StructDecl
*Definition: structs.* A struct declaration has:

* a name $`S`, and fields $`(f : t)^*`;
* how its values can be copied;
* whether it is `@fieldwise_init`, in which case $`S(e^*)` initializes its
  fields from its arguments, in order;
* an optional initializer $`\mathsf{\_\_init\_\_}(\mathsf{out}~\mathsf{self}, \dots)`;
* the body of an optional destructor
  $`\mathsf{\_\_deinit\_\_}(\mathsf{deinit}~\mathsf{self})`, also written
  $`\mathsf{\_\_del\_\_}`, its older name;
* its other methods;
* the initializers it declares before the last. A construction chooses among
  all of them, and an initializer may not repeat the synthesized one. The
  destructor declarations follow them, in source order, and
  `deinitDecls` gives them; a struct that makes two is invalid;
* whether it declares `TrivialRegisterPassable`, in which case its values
  are used by value, as an $`\mathsf{Int}`'s are;
* the traits it declares, in the order written;
* whether it is a trait, and if so which of its methods are requirements,
  declared with the body `...`, the others being default bodies;
* whether it is the archetype of a type parameter;
* which of its methods are static, declared after `@staticmethod`: they
  take no receiver, and a call names them through the struct, $`S.m(e^*)`,
  through a type parameter, $`T.m(e^*)`, or through a value, $`p.m(e^*)`;
* which of its initializers are declared `@implicit`, or synthesized by
  `@fieldwise_init("implicit")`: each converts a value where one of the
  struct is expected.

A trait uses the shape of a struct: its declared traits are the traits it
refines, and its methods are its requirements and defaults, in which
`self` has the trait's type. So does the archetype of a type parameter of
a generic function: its declared traits are the parameter's bounds, and
its methods, all requirements, are those the bounds promise.

A struct may declare its own copy initializer,
`__init__(out self, *, copy: Self)`, and its own move initializer,
`__init__(out self, *, deinit move: Self)`; a struct that declares
neither has the ones Mojo synthesizes.
:::

:::readable MojoGrimoire.Core.copyInitName MojoGrimoire.Core.moveInitName MojoGrimoire.Core.initName MojoGrimoire.Core.replacedInitName MojoGrimoire.Core.StructDecl.copyInit MojoGrimoire.Core.StructDecl.moveInit
*Definition: a struct's own copy and move initializers.* A struct keeps
its copy and move initializers among its methods, under names that no
method of a program can have. A construction never calls them: only a
copy and a move do. Each is an initializer, as `__init__` is.
:::

:::readable MojoGrimoire.Core.StructDecl.readsLate
*Definition: a struct whose parts are read late.* It has both `__getitem__` and
`__setitem__`, or both `__getattr__` and `__setattr__`.
:::

:::readable MojoGrimoire.Core.StructDecl.deinitDecls
*Definition: destructor declarations.* The destructor declarations of a
struct, `__deinit__` and its older name `__del__`, in source order. A
struct makes at most one: a second declaration is invalid.
:::

:::readable MojoGrimoire.Core.StructDecl.earlierInits
*Definition: earlier initializers.* The initializers a struct declares
before its last, in source order, without its destructor declarations.
:::

:::readable MojoGrimoire.Core.StructDecl.variant
*Definition: one of several initializers.* A construction sees the struct
with the one initializer that it runs. The first overload names of a struct
are those of its earlier initializers, in source order. The next is that of
the initializer that `@fieldwise_init` synthesizes beside a written one. The
last written one has the name of the struct.
:::

:::readable MojoGrimoire.Core.Member MojoGrimoire.Core.Decl
*Definition: the order of declarations.* Where a declaration stands in the
source:

```grammar MojoGrimoire.Core.Member
m
field   \mathsf{field}~i
init    \mathsf{\_\_init\_\_}
deinit  \mathsf{\_\_deinit\_\_}
method  \mathsf{method}~i
```

```grammar MojoGrimoire.Core.Decl
d
func    \mathsf{function}~i
struct  \mathsf{struct}~i~m^*
```

A member of a struct is its $`i`-th field, its initializer, its destructor
or its $`i`-th other method. A declaration of a program is its $`i`-th
function, or its $`i`-th struct with the order of its members. Some
errors of a program are reported in the order of the source.
:::

:::readable MojoGrimoire.Core.Index
*Definition: tables of names.* The tables of a list of structs and a list of
functions give for each name what a search of the lists gives: the first
declaration of that name. They also give which names several functions have,
what each name stands for as a method, whether a struct declares a copy or a move
initializer, and whether the parts of one are read late.
:::

:::readable MojoGrimoire.Core.Program MojoGrimoire.Core.writtenName MojoGrimoire.Core.writtenName.go MojoGrimoire.Core.ofOtherFile MojoGrimoire.Core.importedCheck MojoGrimoire.Core.isImportedCheck MojoGrimoire.Core.isImported MojoGrimoire.Core.instanceName MojoGrimoire.Core.typeArgText MojoGrimoire.Core.typeArgTexts MojoGrimoire.Core.Program.shownName MojoGrimoire.Core.Program.moduleOf
*Definition: programs.* A program is a list of structs and a list of
functions, with the order of its declarations in the source, which is
empty for a program that has no source, and the type parameters of each
generic function, each with the traits that bound it, and the default
values and the markers `/` and `*` of each function's parameters, and the
decorators of each declaration that Mojo's syntax does not keep with it, under its
name, or `S.m` for a method, and the functions of the standard library that
it imports. A program with code of compile time also has the
signature in brackets of each declaration whose parameters there are more than
bounded types, and its constants, which run no code of their own. A program
says which of its structs stand for an `enum` or a `union`, with their cases,
which variables each function made from generic code copies and never moves, and which types
the type parameters of a declaration that stands for a generic one were given. It runs by
calling the function $`\mathsf{main}`. Two programs are equal when all of these
are. A program may also carry tables of its names, which say nothing more, and
all tables are equal.

An instance of a generic function is named by the function and its type
arguments, `g[S, Int]`, as a call writes them.
In a program of several files the name of a declaration ends in the number
of its file, 0 for the main one, after a mark that no file writes before a
digit. Its written name is the one without them. Where the main file imports a
declaration by name, a further one with 00 after the mark holds what is checked
there.

A value of a struct writes itself with its written name, or with the name that
the program gives for a struct with parameters, which says their values. Deep in
the name of another type, the name of the file comes before it.
:::

:::readable MojoGrimoire.Core.StructDecl.defaultMembers MojoGrimoire.Core.completeIndices MojoGrimoire.Core.completeIndices_perm MojoGrimoire.Core.StructDecl.completeMembers MojoGrimoire.Core.Program.completeOrder MojoGrimoire.Core.Program.declOrder
*Definition: the order of a program.* A complete order lists every
function, struct, field and method by its index exactly once, with one
entry for each defined initializer and destructor. Each group's indices
are a permutation of the indices in bounds. Only the last explicit
initializer has an entry when it replaces an earlier one.

A complete recorded order preserves the positions the program supplied.
A missing, repeated or out-of-range entry anywhere selects the full
default order for all declarations. This order visits the structs
and then the functions, with each struct's fields, initializer,
destructor and methods in that order. An empty order uses the same
default.
:::

:::readable MojoGrimoire.Core.deinitDecl
*Definition: destructors.* A destructor is the function
$`\mathsf{\_\_deinit\_\_}(\mathsf{deinit}~\mathsf{self})` of its
struct that returns nothing and does not raise.
:::

:::readable MojoGrimoire.Core.passedInRegisters
*Register-passable structs.* A struct is register-passable when it
declares `TrivialRegisterPassable` or `RegisterPassable`.
:::

:::readable MojoGrimoire.Core.trivialType MojoGrimoire.Core.trivialStructs
*Trivial destruction.* A number, a Boolean, a function, a pointer or `None` needs
no destruction. An array inherits this property from its element type.
A struct needs no destruction if it has no destructor and each field
needs none. A String and a list each own their storage. A moved element has already left
its slot.
:::

```pins
MojoGrimoire.Core.Index 11918565948755908359

MojoGrimoire.Core.Param 15254264730588750988

MojoGrimoire.Core.FunDecl 17134036899239707074

MojoGrimoire.Core.FunDecl.resultOut 13934803187809654376

MojoGrimoire.Core.Copying 6297036913896180406

MojoGrimoire.Core.StructDecl 9465687906930788237

MojoGrimoire.Core.StructDecl.deinitDecls 12651420790289824352

MojoGrimoire.Core.Member 8544974430947916921

MojoGrimoire.Core.Decl 13623199464113873727

MojoGrimoire.Core.Program 4231199243494716360

MojoGrimoire.Core.StructDecl.defaultMembers 10544422209786645744

MojoGrimoire.Core.completeIndices 6465141614472743786

MojoGrimoire.Core.completeIndices_perm 7112229193325339141

MojoGrimoire.Core.StructDecl.completeMembers 1981090201351236384

MojoGrimoire.Core.Program.completeOrder 16347202198147346589

MojoGrimoire.Core.Program.declOrder 11425768525802433698

MojoGrimoire.Core.deinitDecl 13754138487372944589

MojoGrimoire.Core.passedInRegisters 8058881798932440226

MojoGrimoire.Core.trivialType 4586787222835037754

MojoGrimoire.Core.trivialStructs 7781105027673827858

MojoGrimoire.Core.StructDecl.earlierInits 15984482741366958661

MojoGrimoire.Core.instanceName 12333811171673600949

MojoGrimoire.Core.typeArgText 17750316242830905191

MojoGrimoire.Core.copyInitName 17356156554702282061

MojoGrimoire.Core.moveInitName 13275869960530822276

MojoGrimoire.Core.initName 173259638314264464

MojoGrimoire.Core.StructDecl.copyInit 13781206663176095396

MojoGrimoire.Core.StructDecl.moveInit 12270400619821282537

MojoGrimoire.Core.StructDecl.readsLate 1583557382926766283

MojoGrimoire.Core.replacedInitName 5103058342438591837

MojoGrimoire.Core.StructDecl.variant 7984614042428567361

MojoGrimoire.Core.typeArgTexts 7669392319903073273

MojoGrimoire.Core.Program.shownName 5801967210748737850

MojoGrimoire.Core.Program.moduleOf 14330229431672458210

MojoGrimoire.Core.writtenName 16550176087896361945

MojoGrimoire.Core.writtenName.go 3280860329992544278

MojoGrimoire.Core.ofOtherFile 17903247645640557117

MojoGrimoire.Core.importedCheck 9008065754612252462

MojoGrimoire.Core.isImportedCheck 4411764662930284658

MojoGrimoire.Core.isImported 1938566622513857265

MojoGrimoire.Core.FunDecl.effect 1555164082444417809

MojoGrimoire.Core.FunDecl.error 5047227934822532230

MojoGrimoire.Core.Markers.written 16445696680147194531

MojoGrimoire.Core.FunDecl.originNames 3410804488762923773
```
