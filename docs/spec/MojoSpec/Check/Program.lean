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
`copy` redefines the method a copyable struct gives its values, no
initializer repeats the signature of another, its types are
those it declares, no struct lies on a cycle of fields none of which is
through a list, every function and method has parameters of the conventions its
kind allows, every operator method that inference calls takes as many
operands as its operator, every body is accepted, every field of a struct that declares `Copyable`
or `ImplicitlyCopyable` can be copied so, every struct that declares
`TrivialRegisterPassable` has register-passable fields and no destructor,
and it has a `main` that takes
nothing and returns nothing. Validation checks all of it in the type
phase, then checks every body in the flow phase, in Mojo's
order, and a rejection names the first error found, and where.

:::readable MojoGrimoire.Check.BodyResult MojoGrimoire.Check.registerParams MojoGrimoire.Check.checkBody
*Rule: function bodies.* The signature is checked first
(`checkSignature`). An origin names `read`, `mut`, `ref` or `var`
parameters. For a register-passable type, only `ref` can supply an origin
when no declaration that Mojo resolves first may fail
(`resolvesBefore`). A `read` parameter that is a number, a `Bool`, a view, a
`StaticString` or a `TrivialRegisterPassable` struct is passed in a register, as a copy. The body is
checked from the parameters' states on entry (`bodyStates`), with no reference
invalidated and no change recorded, and from what the callees of the program resolve to
(`resolvedInOrder`), which every body of the program shares. If its end can be reached, the result type must be
$`\mathsf{None}` and no reference returned, and the state there is
checked as at a return.
The body is checked in the phase it is given, and in the flow phase up
to the stage it is given. A body that holds a `break` or a `continue`
outside any loop, at a point that can be reached, gives the first such
statement, `notInLoop` (`exitOutside`); otherwise a body that can reach its end where it
must return a result gives its missing return instead of the check at a
return. The flow phase reports either first. The type phase then checks a function that
Mojo evaluates itself (`checkEvaluated`). An `@unavailable` function has no body to
check. The body also gives what the
instantiation phase records in it (`InstEvent`).
The targets that the pointers among the parameters leave open are places of the
body that hold a value (`openStates`).
:::

:::readable MojoGrimoire.Check.resolvesBefore (pin := MojoGrimoire.Check.resolvedBefore)
*Rule: what may resolve before a signature.* Earlier declarations follow
type order, so all overloads take their turn at the first declaration
of their name. A function resolves cleanly before its origin when no
declaration that Mojo may resolve first (`resolvedBefore`) has an
error in its parameters, its conventions or its result, or an origin
that names no parameter. Another register-passable origin gives the
same error, so two such origins cannot mask each other. No earlier
struct may have an error in its fields, its destructor or its last
initializer. An error in an earlier initializer, or two initializers
of one signature, does not come first.
Only then does a register-passable parameter in the origin, passed
without `ref`, give `escapingReference`. A cycle of arrays does not come
first: Mojo rejects it after the struct's members.
:::

:::readable MojoGrimoire.Check.checkFun MojoGrimoire.Check.checkMethod MojoGrimoire.Check.checkInit (pin := MojoGrimoire.Check.operatorArity) (pin := MojoGrimoire.Check.operatorMisfit)
*Rule: functions, methods and initializers.* A function's body is checked.
A method's first input is its receiver. Its name is arbitrary, its
type is the enclosing struct $`S` and its convention may be `imm`,
`mut`, `ref`, `var` or `deinit`. A leading `out` result is skipped
when finding the receiver. An absent or wrongly typed receiver gives
`invalidSelf`. A second `out` gives `invalidConvention`. A later `deinit`
of another type gives `invalidSelf`. In the special `out self` form outside
initializers, a declared result gives `invalidReturn` and `self` has type $`\mathsf{None}` in the body. An
operator method has the operand bounds given by `operatorArity`,
counting all parameters except `out`. A wrong count gives
`arityMismatch` even on an unused method. An in-place
method with the right operand count must return nothing
(`invalidReturn` otherwise). At one operand `__mlir_i1__` requires the
result `__mlir_type.i1`, outside the subset, so it gives `invalidReturn`.
Mojo reports these errors (`operatorMisfit`) at the first lookup or
after the functions' bodies if unused.
Signature checks (`methodHead`) cover the types, the names of the
origin, the remaining register-passable origins, the receiver, the operand
count and any result requirement in order. A decorator that Mojo does not know
is an error after the body (`unknownDecorators`).
An initializer's first parameter is `out self` of type $`S`, and it
returns nothing.
Each is checked in the phase it is given. An instance of a generic
function is not checked again: its function was checked against its
bounds, which its type arguments meet.
:::

:::readable MojoGrimoire.Check.memberCheck MojoGrimoire.Check.checkStruct MojoGrimoire.Check.memberName MojoGrimoire.Check.addGroup MojoGrimoire.Check.orderedMembers MojoGrimoire.Check.repeatedBefore
*Rule: structs.* A struct's methods have distinct names or are overloads: Mojo checks a
name's declarations together, in their order, and the names in the order
they first appear, so a method that redefines an earlier one of its name
is rejected there, after that earlier declaration's body and before the
names that follow. A second declaration with an invalid receiver, a
missing input type, a wrong operand count or an invalid operator
result has its signature checked before a
redefinition can be reported. Its members are checked once every
free function and every struct's own declaration is: its initializer, its
destructor, checked with the single parameter `deinit self`, and its
methods, each with
its signature and its body, in that order (`memberCheck`, which the flow
phase uses too); an instance of a generic method is not checked again. After the source methods and before the supplied
methods, a `Comparable` struct must have its required strict order; one
that is supplied no method has it checked after every rejected cycle of
its fields.
The copy initializer that Mojo synthesizes is
checked right after `__init__`: the struct's copyability holds, and no
field that holds an $`\mathsf{ImplicitlyCopyable}` struct by value, taken
in order, leads to a rejected cycle when it is copied. Otherwise no field
leads to a rejected cycle when it is destroyed, checked after the last
member; then the copyability of a struct that declares no `__init__`,
with its fields' cycles when they are copied; then no field leads to a
rejected cycle when it is moved. A field leads to a rejected cycle when the search from it
enters a struct a second time, which is rejected there, whether or not
the struct checked lies on that cycle.

A trait is checked as a struct, with two differences: it holds no field,
its first one being `invalidType`, and a requirement, a method whose body
is `...`, has only its signature checked. So has each method of the
archetype of a type parameter, all of them requirements.
:::

:::readable MojoGrimoire.Check.checkCopying MojoGrimoire.Check.located
*Rule: copyable structs.* A struct that declares `Copyable` and writes no copy
initializer of its own gets a copy
initializer synthesized from its fields, so each field's type must be
copyable; one that declares `ImplicitlyCopyable` needs each field's type
implicitly copyable. A type that only an extension makes `Copyable` counts here. Otherwise the struct is rejected with
`uncopyableField`, naming its first such field, as Mojo does at
the declaration, even when nothing copies the struct. A struct that declares its
own copy initializer has none synthesized, so its fields may be of any type. Where `Copyable`
has a condition, the fields are checked with the condition known, once. A field's
struct is copyable as it declares, whatever its own fields. In the
copy initializer after `__init__`, a field that can be copied but
leads to a rejected cycle when it is copied is the error at its place
too, at the
struct the search enters again. The type phase locates the error of each
body there, or gives its missing return (`located`).
The hidden list of an optional value is copied when what it holds is.
:::

:::readable MojoGrimoire.Check.declBodies MojoGrimoire.Check.checkFlow
*Rule: the flow phase.* A program is checked in three phases, the type
phase, the flow phase and the instantiation phase
(`MojoGrimoire.Check.checkProgram`), and is rejected with the first error
of the first phase that finds one: Mojo reports its errors in
tiers. The type phase has its own section, "The type phase".

The flow phase follows Mojo's pass manager. First,
the first missing return in the order of the declarations is rejected.
Then each body is checked in the order of the declarations, the members
of the structs interleaved with the free functions (`declBodies`), up to
every stage. A body with no such error may still destroy a value that must be
destroyed by a call (`MojoGrimoire.Check.abandonedValue`),
`missingExplicitDestruction`. When the check finds a value that may not end, it is made again
up to the stage of uses, whose error comes first: so a value that may not
end comes after the body's uses and what it leaves at a return.
Last, `main` must be declared.
:::

:::readable MojoGrimoire.Check.Stmt.unraised MojoGrimoire.Check.blockUnraised
*Rule: a loop that may raise where nothing may.* A `for` whose pattern tests the length of a sequence is a
`raisingCall` in a function without `raises`. That comes after every other error of the function's body.
:::

```pins
MojoGrimoire.Check.BodyResult 5965758780483627330

MojoGrimoire.Check.checkBody 6867623822061106279

MojoGrimoire.Check.resolvesBefore 7162634945645058829

MojoGrimoire.Check.resolvedBefore 5966507619971520559

MojoGrimoire.Check.checkFun 16933017291382026978

MojoGrimoire.Check.checkMethod 7681785142823078703

MojoGrimoire.Check.checkInit 16051491262181672260

MojoGrimoire.Check.operatorArity 4946874952744500260

MojoGrimoire.Check.operatorMisfit 13601727014169234870

MojoGrimoire.Check.memberCheck 11355793474920159978

MojoGrimoire.Check.checkStruct 6029481746774272781

MojoGrimoire.Check.checkCopying 8364274064473649916

MojoGrimoire.Check.located 16796575033288478659

MojoGrimoire.Check.declBodies 16004636168717058669

MojoGrimoire.Check.checkFlow 16233479637285122525

MojoGrimoire.Check.memberName 5103511501470906727

MojoGrimoire.Check.addGroup 7937699955569334868

MojoGrimoire.Check.orderedMembers 2681722733459363892

MojoGrimoire.Check.repeatedBefore 11879538039095498778

MojoGrimoire.Check.registerParams 17365860186186394787

MojoGrimoire.Check.Stmt.unraised 583200263291095885

MojoGrimoire.Check.blockUnraised 4517267772932193055
```
