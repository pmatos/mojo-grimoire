import VersoManual
import MojoGrimoire.Check.Program
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Program`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Programs: readable blocks" =>

:::moduleDocs
:::

The checking of whole programs: their declarations, and the body of every
function, method, initializer and destructor.

A program is accepted when its names are declared once, no initializer
of a `@fieldwise_init` struct repeats the one it synthesizes, no field named
`copy` redefines the method a copyable struct gives its values, its types are
those it declares, no struct lies on a cycle of fields none of which is
through a list, every function and method has parameters of the conventions its
kind allows, every operator method that inference calls takes as many
operands as its operator, every body is accepted, every field of a struct that declares `Copyable`
or `ImplicitlyCopyable` can be copied so, and it has a `main` that takes
nothing and returns nothing. Validation checks all of it in the type
phase, then checks every body in the flow phase, in Mojo's
order, and a rejection names the first error found, and where.

:::readable MojoGrimoire.Check.checkDistinct
*Rule: declarations.* Names that must be unique are rejected when one
repeats. The conventions of each declaration's parameters are checked on
the declaration alone (`MojoGrimoire.Check.Shape`).
:::

:::readable MojoGrimoire.Check.BodyResult MojoGrimoire.Check.checkSignature MojoGrimoire.Check.checkBody
*Rule: function bodies.* The signature: the parameters have distinct names
and declarable types, and the result type is declarable or $`\mathsf{None}`; a type in
which a variable hides a name is `valueAsType`, and a type that names a
struct the program does not declare is `unknownVariable`. An origin
names parameters passed as locations, and needs a result; it names no
`read` parameter of a type used by value (`byValueIn`) when no
declaration that Mojo resolves first may fail (`resolvesBefore`). The body is
checked from the parameters' states on entry (`bodyStates`), with no reference
invalidated and no change recorded, and with the test of an
$`\mathsf{Int}` or a list rejected when it is checked for a constant
test (`checkFolded`). If its end can be reached,
the result type must be $`\mathsf{None}`, and the state there is checked
as at a return.
The body is checked in the phase it is given, and in the flow phase up
to the stage it is given. A body that can reach its end where it must
return a result gives its missing return instead of the check at a
return; the flow phase reports it first. The body also gives what the
instantiation phase records in it (`InstEvent`).
:::

:::readable MojoGrimoire.Check.resolvesBefore (pin := MojoGrimoire.Check.resolvedBefore)
*Rule: what may resolve before a signature.* A function resolves
cleanly before its origin when no declaration that Mojo may resolve
first (`resolvedBefore`) has an error in its parameters, its conventions
or its result, or an origin that names no parameter or a `mut` or `var`
$`\mathsf{Int}`, $`\mathsf{Bool}` or $`\mathsf{None}`, and no such struct
an error in its fields. So an origin
that names a `read` parameter of a type used by value (`byValueIn`), which Mojo finds as it resolves that function, is
$`\mathsf{escapingReference}` only then; otherwise the other error is
reported, as before. Nor is it so when one of those structs
declares no destructor and has a field of arrays on a rejected cycle,
which Mojo reports as it resolves the struct, nor in a program that declares a
struct named one of the names the specification treats as builtin while
resolving signatures.
:::

:::readable MojoGrimoire.Check.checkFun MojoGrimoire.Check.checkMethod MojoGrimoire.Check.checkInit (pin := MojoGrimoire.Check.operatorArity) (pin := MojoGrimoire.Check.operatorMisfit)
*Rule: functions, methods and initializers.* A function's body is checked.
A method of the struct $`S` has a first parameter `self` of type $`S`,
`read`, `mut`, `var`, `ref` or `out`; a second `out` parameter is
`invalidConvention`, so a method whose `self` is `out` takes no later
one, and so is a `deinit` one of another type than $`S`. A method whose `self` is `out` returns nothing (with a result it is
`invalidReturn`), its self argument is the parameter after `self`, which
is there and of the type $`S` ($`\mathtt{invalidSelf}` otherwise), and its
`self` has the type $`\mathsf{None}` ($`\mathtt{outSelfState}`). An
operator method that inference calls
takes as many operands, `self` among them, as its operator: two for a
binary, reflected or in-place operator and one for `__neg__` and
`__bool__`; otherwise `arityMismatch` (`operatorMisfit`). The
method's check reports it once the functions' bodies are checked, as
Mojo does unless a body looked the method up first, where it is
reported instead. An initializer's first parameter is
`out self` of type $`S`, and it returns nothing.
Each is checked in the phase it is given.
:::

:::readable MojoGrimoire.Check.checkFieldDecls MojoGrimoire.Check.checkCopyField MojoGrimoire.Check.checkInitList MojoGrimoire.Check.checkInitDecls MojoGrimoire.Check.containerStruct MojoGrimoire.Check.nestedContainer MojoGrimoire.Check.resolveStruct
*Rule: struct declarations.* A struct's declaration is resolved at its
place in the source, or earlier, when a struct resolved before it reaches
it. Its fields have distinct names, no method has a field's name, its
destructor has the shape of a destructor (`checkDeinitShape`), and its
fields declarable types. Then the signature and shape of each of
its initializers, in the order they are declared: `out self` of the
struct's type, then parameters of declarable types with distinct names,
and no result. The destructor declarations, kept beside the replaced
initializers, are no initializers: each is checked for its own shape.
Then no initializer of a
`@fieldwise_init` struct repeats the one it synthesizes
(`repeatedFieldwise`), `duplicate`, as Mojo reports "'S' has an
explicitly declared fieldwise initializer" here. Then, field by field, a field that is a
list or an array of a struct, at any depth, resolves that struct now if
it is not resolved yet. A struct that declares no destructor,
`__deinit__` or its older name `__del__`, gets one synthesized,
which needs each such field's type to be `Deinitable`: a
field whose struct is still being resolved closes a cycle and is rejected
there, `recursiveStruct`, when it lies on a cycle with no field through a
list; the others are accepted, which Appendix A lists as a divergence. A struct that declares either
goes on only through a field of lists or arrays of lists or
arrays, and is never rejected so. A field of a struct type leads nowhere.
Lastly, a struct whose values a trait makes copyable, explicitly or
implicitly, has the method `copy`, so a field named `copy` redefines it,
`duplicate` (`checkCopyField`); Mojo reports it here too, at the end of
the declaration, before the struct's other methods and every body.
:::

:::readable MojoGrimoire.Check.memberCheck MojoGrimoire.Check.checkStruct
*Rule: structs.* A struct's members are checked once every free function
and every struct's own declaration is: its initializer, its destructor,
checked with the single parameter `deinit self`, and its methods, each with
its signature and its body, in their order (`memberCheck`, which the flow
phase uses too). The copy initializer that Mojo synthesizes is
checked right after `__init__`: the struct's copyability holds, and for
an implicit one no field, taken in order, leads to a rejected cycle back to
the struct. Otherwise no field leads to such a cycle, checked after the
last member, and then the copyability of a struct that declares no
`__init__`.
:::

:::readable MojoGrimoire.Check.checkCopying MojoGrimoire.Check.located
*Rule: copyable structs.* A struct that declares `Copyable` gets a copy
initializer synthesized from its fields, so each field's type must be
copyable; one that declares `ImplicitlyCopyable` needs each field's type
implicitly copyable. Otherwise the struct is rejected with
`uncopyableField`, naming its first such field, as Mojo does at
the declaration, even when nothing copies the struct. A field's
struct is copyable as it declares, whatever its own fields. In the
implicit copy initializer after `__init__`, a field on a rejected cycle
is the error at its place too. The type phase locates the error of each
body there, or gives its missing return (`located`).
:::

:::readable MojoGrimoire.Check.checkTypes MojoGrimoire.Check.declBodies MojoGrimoire.Check.checkFlow
*Rule: programs.* A program is checked in three phases, the type phase,
the flow phase and the instantiation phase
(`MojoGrimoire.Check.checkProgram`), and is rejected with the first error
of the first phase that finds one: Mojo reports its errors in
tiers.

The type phase follows Mojo's first pass. First, no
struct has the name of another struct or of a function. Then, in the
order of the declarations in the source, each free function, `main`'s
parameters and result resolved before it must take nothing and return
nothing, before its conventions and body, and
a function of the name of an earlier one at its place; and each struct's
own declaration, resolved unless a struct before it resolved it
(`resolveStruct`), and then no two of its methods have one name. Last,
each struct's members, in the order of the declarations. A body that can reach its end without returning the result
it declares is not rejected there: the type phase gives it to the flow
phase.

The flow phase follows Mojo's pass manager. First,
the first missing return in the order of the declarations is rejected.
Then each body is checked in the order of the declarations, the members
of the structs interleaved with the free functions (`declBodies`), up to
every stage. When that finds a value that may not end, it is checked again
up to the stage of uses, whose error comes first: so a value that may not
end comes after the body's uses and what it leaves at a return.
Last, `main` must be declared.
:::

```pins
MojoGrimoire.Check.checkDistinct 11816127125804813338

MojoGrimoire.Check.BodyResult 17882839694158875064

MojoGrimoire.Check.checkSignature 9849106702708647902

MojoGrimoire.Check.checkBody 7389041654626522985

MojoGrimoire.Check.resolvesBefore 17440066570594816534

MojoGrimoire.Check.resolvedBefore 5316218493113587304

MojoGrimoire.Check.checkFun 1573936738376676730

MojoGrimoire.Check.checkMethod 12805413075603566687

MojoGrimoire.Check.checkInit 12515310871840989268

MojoGrimoire.Check.operatorArity 178871593714400395

MojoGrimoire.Check.operatorMisfit 9215680027990845174

MojoGrimoire.Check.checkFieldDecls 838745614000418311

MojoGrimoire.Check.checkCopyField 3576141401962622404

MojoGrimoire.Check.checkInitList 8296459294733519562

MojoGrimoire.Check.checkInitDecls 1559979498572528658

MojoGrimoire.Check.containerStruct 13179957797239373147

MojoGrimoire.Check.nestedContainer 8189343124578578157

MojoGrimoire.Check.resolveStruct 16463340926446113534

MojoGrimoire.Check.memberCheck 5169084219601024924

MojoGrimoire.Check.checkStruct 3588672030692880556

MojoGrimoire.Check.checkCopying 7994451114447769726

MojoGrimoire.Check.located 3041557527262072667

MojoGrimoire.Check.checkTypes 14746846609288866325

MojoGrimoire.Check.declBodies 15604714350986024746

MojoGrimoire.Check.checkFlow 3758392472820111538
```
