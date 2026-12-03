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

:::moduleDocs (fingerprint := "9620805079177117047")
:::

The checking of whole programs: their declarations, and the body of every
function, method, initializer and destructor.

A program is accepted when its names are declared once, no initializer
of a `@fieldwise_init` struct repeats the one it synthesizes, its types are
those it declares, no struct lies on a cycle of fields that the fixed compiler
rejects, every function and method has parameters of the conventions its
kind allows, every operator method that inference calls takes as many
operands as its operator, every body is accepted, every field of a struct that declares `Copyable`
or `ImplicitlyCopyable` can be copied so, and it has a `main` that takes
nothing and returns nothing. The checker checks all of it in the type
phase, then checks every body in the flow phase, in the compiler's
order, and a rejection names the first error found, and where.

:::readable MojoGrimoire.Check.paramState (fingerprint := "17933977108324489146")
*Definition: parameters on entry.* A `read` parameter is read-only, a
`ref` parameter held as one, read-only too but subscripted as one that
may change (#282), a `mut` parameter mutable, a `var` parameter owned, the
`self` of `__init__` constructing and wholly uninitialized, and the
`self` of `__deinit__` dying. No parameter starts with a field moved out,
touched or built from its fields, and each holds its whole value but the
`self` of `__init__`, which holds nothing.
:::

:::readable MojoGrimoire.Check.checkDistinct MojoGrimoire.Check.checkConventions (fingerprint := "3840921892517559410")
*Rule: declarations.* Names that must be unique are rejected when one
repeats. Only the `self` of `__init__` may be `out`, and only the
`self` of `__deinit__` `deinit`.
:::

:::readable MojoGrimoire.Check.BodyResult MojoGrimoire.Check.checkSignature MojoGrimoire.Check.checkBody (fingerprint := "4164140981289952487")
*Rule: function bodies.* The signature: the parameters have distinct names
and declarable types, and the result type is declarable or $`\mathsf{None}`; a type in
which a variable hides a name is `valueAsType`, in that order. An origin
names parameters passed as locations, and needs a result; it names no
`read` parameter of type $`\mathsf{Int}` or $`\mathsf{Bool}` when no
declaration that the compiler resolves first may fail (`resolvesBefore`). The body is
checked from the parameters' states on entry, with no reference
invalidated and no change recorded, and with the test of an
$`\mathsf{Int}` or a list rejected when it is checked for a constant
test (`checkFolded`, #346). If its end can be reached,
the result type must be $`\mathsf{None}`, and the state there is checked
as at a return.
The body is checked in the phase it is given, and in the flow phase up
to the stage it is given. A body that can reach its end where it must
return a result gives its missing return instead of the check at a
return; the flow phase reports it first. The body also gives what the
instantiation phase records in it (`InstEvent`).
:::

:::readable MojoGrimoire.Check.checkMethodShape MojoGrimoire.Check.checkInitShape MojoGrimoire.Check.resolvesBefore (pin := MojoGrimoire.Check.resolvedBefore) (fingerprint := "13007577677051937906")
*Rule: what may resolve before a signature.* The shape of a method's and an
initializer's parameters is checked on its own. A function resolves
cleanly before its origin when no declaration that the compiler may resolve
first (`resolvedBefore`) has an error in its parameters, its conventions
or its result, or an origin that names no parameter or a `mut` or `var`
$`\mathsf{Int}`, $`\mathsf{Bool}` or $`\mathsf{None}`, and no such struct
an error in its fields. So an origin
that names a `read` $`\mathsf{Int}` or $`\mathsf{Bool}`, which the
compiler finds as it resolves that function, is
$`\mathsf{escapingReference}` only then; otherwise the other error is
reported, as before (#225, #231). Nor is it so when one of those structs
declares no destructor and has a field of arrays on a rejected cycle,
which the compiler reports as it resolves the struct, nor in a program
that declares a struct named like a type or a name of the prelude.
:::

:::readable MojoGrimoire.Check.checkFun MojoGrimoire.Check.checkMethod MojoGrimoire.Check.checkInit (pin := MojoGrimoire.Check.operatorArity) (pin := MojoGrimoire.Check.operatorMisfit) (fingerprint := "12935058099033858666")
*Rule: functions, methods and initializers.* A function's body is checked.
A method of the struct $`S` has a first parameter `self` of type $`S`,
`read`, `mut`, `var` or `ref`. An operator method that inference calls
takes as many operands, `self` among them, as its operator: two for a
binary, reflected or in-place operator and one for `__neg__` and
`__bool__`; otherwise `arityMismatch` (#191, `operatorMisfit`). The
method's check reports it once the functions' bodies are checked, as
the compiler does unless a body looked the method up first, where it is
reported instead (#231). An initializer's first parameter is
`out self` of type $`S`, and it returns nothing.
Each is checked in the phase it is given.
:::

:::readable MojoGrimoire.Check.checkFieldDecls MojoGrimoire.Check.containerStruct MojoGrimoire.Check.nestedContainer MojoGrimoire.Check.resolveStruct (fingerprint := "11397188635827698213")
*Rule: struct declarations.* A struct's declaration is resolved at its
place in the source, or earlier, when a struct resolved before it reaches
it (#358). Its fields have distinct names, no method has a field's name,
and its fields declarable types. Then no initializer of a
`@fieldwise_init` struct repeats the one it synthesizes
(`repeatedFieldwise`), `duplicate`, as the compiler reports "'S' has an
explicitly declared fieldwise initializer" here (#449). Then, field by field, a field that is a
list or an array of a struct, at any depth, resolves that struct now if
it is not resolved yet. A struct that declares no `__deinit__`, nor a
method `__del__`, the destructor's older name, gets one synthesized,
which needs each such field's type to be `Deinitable`: a
field whose struct is still being resolved closes a cycle and is rejected
there, `recursiveStruct`, when it lies on a cycle with no field through a
list; the fixed compiler accepts the others (D-0006). A struct that declares either
goes on only through a field of lists or arrays of lists or
arrays, and is never rejected so. A field of a struct type leads nowhere.
:::

:::readable MojoGrimoire.Check.memberCheck MojoGrimoire.Check.checkStruct (fingerprint := "3562017170908064813")
*Rule: structs.* A struct's members are checked once every free function
and every struct's own declaration is: its initializer, its destructor,
checked with the single parameter `deinit self`, and its methods, each with
its signature and its body, in their order (`memberCheck`, which the flow
phase uses too). The copy initializer that the compiler synthesizes is
checked right after `__init__`: the struct's copyability holds, and for
an implicit one no field, taken in order, leads to a rejected cycle back to
the struct. Otherwise no field leads to such a cycle, checked after the
last member, and then the copyability of a struct that declares no
`__init__` (#164).
:::

:::readable MojoGrimoire.Check.checkCopying MojoGrimoire.Check.located (fingerprint := "11841583936570447118")
*Rule: copyable structs.* A struct that declares `Copyable` gets a copy
initializer synthesized from its fields, so each field's type must be
copyable; one that declares `ImplicitlyCopyable` needs each field's type
implicitly copyable. Otherwise the struct is rejected with
`uncopyableField`, naming its first such field, as the compiler does at
the declaration, even when nothing copies the struct (#164). A field's
struct is copyable as it declares, whatever its own fields. In the
implicit copy initializer after `__init__`, a field on a rejected cycle
is the error at its place too. The type phase locates the error of each
body there, or gives its missing return (`located`).
:::

:::readable MojoGrimoire.Check.checkTypes MojoGrimoire.Check.declBodies MojoGrimoire.Check.checkFlow (fingerprint := "15289560806803639064")
*Rule: programs.* A program is checked in three phases, the type phase,
the flow phase and the instantiation phase
(`MojoGrimoire.Check.checkProgram`), and is rejected with the first error
of the first phase that finds one: the compiler reports its errors in
tiers.

The type phase follows the compiler's first pass (#96 part 6). First, no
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

The flow phase follows the compiler's pass manager (#96 part 5). First,
the first missing return in the order of the declarations is rejected.
Then each body is checked in the order of the declarations, the members
of the structs interleaved with the free functions (`declBodies`), up to
every stage. When that finds a value that may not end, it is checked again
up to the stage of uses, whose error comes first: so a value that may not
end comes after the body's uses and what it leaves at a return (#159).
Last, `main` must be declared.
:::
