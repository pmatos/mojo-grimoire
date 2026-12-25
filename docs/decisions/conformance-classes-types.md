# Current decisions: conformance, classes of error of type names

This page continues [conformance-classes.md](conformance-classes.md) with
the classes of a type whose name is no type of the program: one that a
variable hides, one that names no declaration, and a struct's conformance
that names no trait.

## Types that a variable hides

Within its scope, a variable or a parameter hides a type of its name in a
type too, as in a call. The compiler gives "cannot use a dynamic value in
type specification" for a whole type, and "cannot use a dynamic value in
a parameter list" for a type inside `List[...]` or `Array[...]`, at any
depth. The name is `Int`, `Bool`, a struct of the program, or any other
name used as a type. It is hidden in a variable's annotation, with an
initializer or not, a parameter's type, a result, `-> ref[a] T` included,
and `List[T]()` and `List[T](...)` wherever they stand. A parameter hides
the types of the parameters after it, the result and the body, not an
earlier parameter's type or its own; a variable, also bound with `ref`,
uninitialized or moved out, hides from after its declaration to the end
of its block, not in its own type. A field hides nothing, and a literal's
type, which the program does not write, is not hidden. `diagnostics.json`
maps both messages, matched whole, to `valueAsType`, and the model reports
it: the parser marks each hidden name before `Self` is resolved and
before inference (`MojoGrimoire.Parse.HiddenTypes`). A call of the
variable stays `missingMethod`. The human ruled this on 2026-11-20 (#193).

Within a function type each named parameter hides its name in later
parameter types and the result, including nested types (#1410). The scope
ends at that function type. Even a field can contain such a binding.
`Ty.markHidden` marks the occurrences before struct lookup, so
`checkTyNames` reports the field's own error before looking up a hidden
struct's conformances. Signatures also resolve each parameter type before
its name, then the result (`annotationError`, `order/fn_scope_*`).

The model reports the error in program order: after an earlier error in
the body, and before the declaration's initializer, its reuse of a name
and the arguments of `List[T](...)`, as the compiler does. Among the
declarations, it takes its place in the type phase's order
([semantics-error-order-types.md](semantics-error-order-types.md#the-order-of-the-type-phase)).
A function's or a method's signature is resolved where a body first
refers to it, and a struct's `__init__` signature with the struct, in
declaration order, as the compiler does
([the order](semantics-error-order-types.md#resolving-a-signature-where-a-body-first-uses-it),
#231). And
`ref r = List[T]()` stays `notAReference`, while `List[T]()` passed to a
`mut` parameter is `valueAsType` of the name it hides, before the
temporary's mutability, as the compiler reports it (#367); any other
temporary passed `mut` is `immutablePlace` (#81).

### A variable named List or Array

On 2026-11-22 the human ruled on #232 that `List[T]` or `Array[T, n]`
in the scope of a variable or parameter of that name is a subscript of
that value, including in an annotation and before a call. Excluding
those variables would lose valid uses of the same names. Their own
declarations still see the enclosing scope. Inference resolves each
written collection name when it knows the variable's type
(`TyEnv.collectionType`), including parameters to the left of a
signature's type. A literal's inferred type never hides a name.

- With an `Int` receiver, a type as the single index is `typeMismatch`.
  The pattern for "cannot be converted from type value … to an instance
  of …" includes the suggestion to instantiate the type, matched whole.
  The two arguments of `Array[T, n]` are `arityMismatch`.
- With a range receiver, an annotation resolves the subscript too.
  An unknown index is `unknownVariable`, a single type as the index
  gives `typeMismatch`, and the two arguments of `Array[T, n]` give
  `arityMismatch`. A local `ref` retains the rule below. In an
  expression such as `List[i]()` with integer `i`, the
  [range getter](semantics-list-ranges.md#range-subscripts) gives
  an integer. Calling it gives `missingMethod` of `__call__` (#239).
  A further subscript, assignment or call still checks the original
  index first. For example, `List[Int][0]` and `List[Int](missing)`
  both give `typeMismatch`. In `Array[List[i], 1]` a declared getter
  checks `i` against its own parameter before the outer subscript.
- With a list or array receiver, a type as an index is
  `noMatchingMethod` of `__getitem__` or `__getitem_param__`,
  respectively. A `Bool` or a struct without a subscript is
  `notAList`, even before an unknown index. Otherwise an unknown name
  in the index comes before its misfit.
- If `List` and `Int` are integer variables, `List[Int]` uses the
  integer index. Its result in an annotation is a dynamic value,
  `valueAsType`. Calling that result is `missingMethod` of `__call__`.
  A local `ref List = x` in an annotation is itself a dynamic value,
  including as a type parameter, where the pin says "cannot use a
  dynamic value in type parameter" (#193). A `ref` parameter follows
  the ordinary parameter rule.

On 2026-12-16 the human assigned the whole message "cannot use a
dynamic value in subscript" to `valueAsType`
([#1522](https://github.com/pmatos/mojo-grimoire/issues/1522#issuecomment-7771683540)).
This is a separate pattern from the type and parameter messages.
For example, with `var List = range(5)` and `var Array = 5`, the inner
subscript in `var x: Array[List[1], 1]` yields an integer value in a
type position. The same applies to a Boolean index accepted by a
declared getter on the local `List`. A missing index name still gives
`unknownVariable`, and an index of the wrong type gives the getter's
own conversion error. In an ordinary expression the outer getter
receives two arguments once the inner one succeeds.

With `var i = 1`, the annotation `Array[i + 1, 1]` on a local integer
or range named `Array` uses a dynamic sum and gives `valueAsType`.
The same dynamic sum in a type position precedes the conversion
required by a Boolean getter in `List[i + 1]`. A bare index name or a
constant sum still reaches the getter's conversion or arity check,
as does the sum `i + 1` in a value expression. For example, the
dynamic sum in `List[(i + 1) * missing]` precedes the unknown name
in a type annotation. In a read the unknown name wins.

The index can involve a struct's declared operator, including the
reflected one. As in other [signature lookups](semantics-error-order-types.md#resolving-a-signature-where-a-body-first-uses-it),
resolve a getter before checking its index and an operator after
checking its operands. Count the arguments and require writable
places for `mut`. A parameter in a function type keeps its convention
inside later annotations. A getter with an `out` result takes the
same index as one with the corresponding return type. A function
variable used as an index follows the [usual conversion rules](semantics-function-values.md).
In the index itself,
`S + 1` with a struct type `S` lacking `__add__` gives `missingMethod`,
while a local integer named `S` makes the same sum a dynamic value.

The suite's `shadow_list_*`, `shadow_array_*`, `shadow_index_*`,
`shadow_nested_subscript` and `shadow_collection_values` programs cover
these cases.

Rejected: `invalidType`, which maps no compiler message, and treating the
programs as outside the subset, exit 3, which would hide a real
disagreement, since the compiler rejects them.

## Types that name no declaration

A type that names a struct the program does not declare is the compiler's
"use of unknown declaration 'Nope'", which `diagnostics.json` maps to
`unknownVariable`. The name stands itself or as the element type of a
list or an array, at any depth, in a variable's annotation, with an
initializer or not, a parameter's type, a result, a struct's field, and
the element type of `List[…]`, with arguments or not. The model reports
`unknownVariable` of the name (`annotationError`), before the declaration's
initializer and a name declared twice. A name hidden by a value instead
gives `valueAsType` at its position (#237, #1410). Inside an empty
literal passed `mut`, `List[Nope]()`, it comes before the temporary's
mutability too (#367). The suite's `rejected/unknown_type_*` programs pin
it.

A name of a function of the program stands for a value, not a type: the
compiler reports "expected a type, not a value", `valueAsType`, and an
overloaded one "cannot form a reference to overloaded declaration",
`ambiguousCall`; inside `List[…]` or `Array[…]` either is a value of the
wrong type for the parameter, `typeMismatch`. The rule and its probes are
in `tests/sweep/error-classes/README.md` (#1596). The model still reports
`unknownVariable` for all of them.

For undeclared types, #237 rejected `invalidType` and treating the
programs as outside the subset. Exit 3 would hide a disagreement.

## Self in a type

In a field type, `Self` denotes the enclosing struct, also under lists
and arrays (#203). This applies when comparing an explicit initializer
to the one synthesized from the fields, before inference. Thus a field
`children: List[Self]` of `Tree` and a parameter `var children: List[Tree]`
have the same type. The usual [cycle rules](conformance-classes-structs.md#cycles-of-structs)
apply. The [December 1 ruling](https://github.com/pmatos/mojo-grimoire/issues/203#issuecomment-7315297463)
included `List[Self]` in D-0006, which the nightly 1.4.0.dev2026121305
fixes.

Outside a struct the pin reports "'Self' type may only be used inside a
struct, trait, or extension" for both a type and a value. In a conformance
list it reports "'Self' type is not available in this context". Both map
to `unknownVariable`, matched whole with the word `Self` written out.
This includes `Self()` in a free function. In `Self(zz)` the unresolved
callee `Self` comes before the argument `zz` (#126,
`order/self_type_call_arg`).
The [December 11 ruling on #1000](https://github.com/pmatos/mojo-grimoire/issues/1000#issuecomment-7612137649)
covers both uses and supersedes the [December 1 choice of `invalidType` on #203](https://github.com/pmatos/mojo-grimoire/issues/203#issuecomment-7315907980)
for the first message. No declaration can be named `Self` (#1000): the rule is in
[syntax-forms](../../tests/sweep/syntax-forms/README.md).
In a method of `T`, `print(Self)` gives the same `notPrintable` as
`print(T)` on the pin. The model still reports `unknownVariable` (#1166).

## Unknown traits of a struct

The compiler resolves each name in a struct's conformance list when it
resolves the struct's declaration. A name that no declaration in scope
has is "use of unknown declaration 'T'", `unknownVariable`, reported at
the struct before its fields and before every body declared after it;
`_` is "cannot read from discard pattern '_'", `unknownVariable` too
(#770). The model records a struct's conformances in the order written
and reports `unknownVariable` for the first name that is not a trait of
the standard library's prelude (`preludeTraits`, #435). The list holds
every trait that the pin's prelude imports, each probed on the pin as
the only conformance of a struct with one `Int` field: the compiler
accepts it, or rejects it only for a requirement the struct does not
implement. The other prelude requirements remain open
([#857](https://github.com/pmatos/mojo-grimoire/issues/857)). The suite's `rejected/struct_unknown_trait*` programs pin the
class and its place, also for a struct resolved early through a field's
list, for one that an earlier function's signature names, whose
conformances that signature checks first under any convention, and for a
second struct whose trait comes before an earlier struct's member.

Only `Copyable`, `ImplicitlyCopyable` and `TrivialRegisterPassable`
change how a struct's values are copied or passed. `RegisterPassable`
restricts which parameters may supply an origin (#225,
[references](semantics-references.md#references)). `Equatable` and
`Comparable` provide [comparison methods](semantics-comparison-traits.md)
without changing copying (`structs/trait_without_copying`). A conformance that
names a declaration which is no trait, a type or a function of the
prelude or of the program's, gets a message from the compiler that no
pattern classes; the model reports `unknownVariable` for it too. A struct
that names itself is `recursiveStruct` in the compiler, and a struct of
the program's that hides a prelude trait of its name is no trait there,
which the model still reads as the trait;
[#638](https://github.com/pmatos/mojo-grimoire/issues/638) tracks all
three. A trait declaration is outside the subset.

Rejected: accepting a conformance that names a declaration of the
program's, which would leave it accepted where the compiler rejects it;
and leaving every conformance name unread, as before, which accepts a
name the compiler rejects.

## Missing method argument types

The compiler's “argument type must be specified” maps to `invalidType`,
matched whole, by the human's ruling on 2026-12-12
([#1173](https://github.com/pmatos/mojo-grimoire/issues/1173#issuecomment-7659842654)).
In an ordinary instance method the receiver can omit its type. A later
input cannot, even if named `self`. The model retains the missing type as
`Ty.unknown` until signature checking, where it reports `invalidType`
(#1128). The printer keeps the annotation absent. The same holds for a
free function, a nested one and a trait's method, and for `*xs` and
`var **k` (probes `variadics/nt_*`).

## Parameter order in a function type

“unnamed argument cannot follow named argument” matches `invalidType`
as a whole message (#1409). Like a missing argument type, it makes the
written type invalid independently of any call or assigned value.
It precedes even an earlier unknown type or repeated name within that
annotation (`order/fn_order_*`).
