import VersoManual
import MojoGrimoire.Check.Shape
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Check.Shape`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Declaration shapes: readable blocks" =>

:::moduleDocs
:::

The conventions the parameters of each declaration may have, checked on
the declaration alone, before its body.

:::readable MojoGrimoire.Check.checkFunctionName MojoGrimoire.Check.checkExtensionName MojoGrimoire.Check.checkOperator MojoGrimoire.Check.checkLibraryMember MojoGrimoire.Check.checkOuts MojoGrimoire.Check.checkConventions (pin := MojoGrimoire.Check.methodOnlyOperator)
*Rule: free functions and conventions.* A free function named `__init__`,
`__deinit__`, `__del__` or an operator name reserved for methods
(`methodOnlyOperator`) gives `notAMethod`. The name is checked at the
declaration or first lookup, before the parameters, result and body. A method of an
extension obeys the same rule after its signature and its number of operands are checked, but may be
named `__init__`.
A member that an extension gives to a type of the library obeys these rules too.
A function or a method has at most one
`out` parameter, its result or its receiver, and a free function has no
`deinit` parameter: only a method's `self`, and a later parameter of its
struct's type, may be `deinit` (`checkMethodShape`). A free function's
`out` parameter named `self` is outside the subset
(`MojoGrimoire.Parse.Subset`), so validation never sees it.
:::

:::readable MojoGrimoire.Check.endsArgument
*Definition: a function of the library that ends its argument.* The function that stands for `c^.deinit_with(f)` with a
closure `f` has a `deinit` parameter, though it is no method: it takes the parts of $`c` out one by one.
:::

:::readable MojoGrimoire.Check.specialFunction MojoGrimoire.Check.checkSpecialFunction (pin := MojoGrimoire.Check.operatorMisfit)
*Rule: a free function with a special name.* A free function may have the
name of an operator that changes its left operand, such as `__iadd__`, or the name
`__await__`. It is held to the rule of the method: two parameters, one for
`__await__`, or `arityMismatch`, and no result of an operator in place, or
`invalidReturn`. No function may have the name `__new__`, which is `invalidSelf` as it is for
a method. This comes after its signature and origins, and before its body.
:::

:::readable MojoGrimoire.Check.checkParamOrder
*Rule: what comes before the names of a signature.* An `abi` whose text
names no conventions is the first error of a signature (`abiError`). Then,
before resolving the names of any input or result, check the order of parameters in every function type
in the signature. This includes initializer and destructor signatures.
An unnamed parameter after a named one gives `invalidType`.
:::

:::readable MojoGrimoire.Check.validParam
*Rule: the type of a parameter.* A parameter may have any type that names a
value, and an `out` parameter may have the type `None` too: its function gives
`None` as its result, once the body has assigned it.
:::

:::readable MojoGrimoire.Check.memberParam MojoGrimoire.Check.memberParams
*Rule: a member's parameters.* Each parameter must have a declarable
type. If it is passed `deinit`, that type must be the enclosing struct
itself, or the error is `invalidSelf`, as it is for `deinit *xs`. Methods and destructors check
these two requirements before checking the name for repetition, one
parameter at a time. Thus an unknown type on the first parameter
precedes a repeated name on a later one.
:::

:::readable MojoGrimoire.Check.checkMethodShape MojoGrimoire.Check.initReceiver MojoGrimoire.Check.checkInitShape
*Rule: methods and initializers.* An ordinary instance method of $`S`
takes its receiver as its first input. It can have any parameter name
and use `imm`, `mut`, `var`, `ref` or `deinit`. An absent receiver or
one whose type differs from $`S` gives `invalidSelf`. A leading `out`
result precedes that input. There is at most one `out` parameter, and
a second gives `invalidConvention`. A later `deinit` parameter of
another type gives `invalidSelf`. A static method takes no receiver, so
none of the receiver's rules apply to it: a first parameter named `self`
is an ordinary one.

The special form `out self` in a method requires the struct's type
and no declared result (`invalidReturn` otherwise). An initializer
starts with `out self` of type $`S`, has no value or reference result,
and takes the other parameters of a free function.
:::

:::readable MojoGrimoire.Check.checkDeinitShape MojoGrimoire.Check.checkDeinitDecls
*Rule: destructors.* A destructor, `__deinit__` or its older name
`__del__`, has one parameter, of the struct's type, passed `deinit` or
`var`, and no result, not even a reference to $`\mathsf{None}`. It does not
raise. Its parameter may be named anything.
The parameter rules above apply before the arity and result checks. A missing
`self` is `invalidSelf`, as is one of another type or another convention;
a second parameter is `arityMismatch`, and a result or `raises` is
$`\mathtt{invalidReturn}`. Its decorators come last (`allDecorators`). A struct declares one destructor: a second declaration is
`duplicate`.
:::

```pins
MojoGrimoire.Check.checkFunctionName 2678162256995129973

MojoGrimoire.Check.methodOnlyOperator 93320746387488202

MojoGrimoire.Check.checkConventions 6838406917484266579

MojoGrimoire.Check.checkParamOrder 9849725628267514875

MojoGrimoire.Check.memberParam 1039613952482523223

MojoGrimoire.Check.memberParams 7867842345021935132

MojoGrimoire.Check.checkMethodShape 6136697994145305399

MojoGrimoire.Check.initReceiver 10112853571120012962

MojoGrimoire.Check.checkInitShape 5521017619598634577

MojoGrimoire.Check.checkDeinitShape 13945268945844279180

MojoGrimoire.Check.checkDeinitDecls 16763203160419936426

MojoGrimoire.Check.checkOuts 336975423373605488

MojoGrimoire.Check.validParam 8536566678542248505

MojoGrimoire.Check.specialFunction 11072715475691652894

MojoGrimoire.Check.checkSpecialFunction 14826207898878227808

MojoGrimoire.Check.operatorMisfit 13601727014169234870

MojoGrimoire.Check.endsArgument 13437621326272462552

MojoGrimoire.Check.checkExtensionName 8515642311940031771

MojoGrimoire.Check.checkOperator 5087115737219198663

MojoGrimoire.Check.checkLibraryMember 9371336317388681313

```
