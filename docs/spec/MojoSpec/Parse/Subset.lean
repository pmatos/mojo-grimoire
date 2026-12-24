import VersoManual
import MojoGrimoire.Parse.Subset
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Subset`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Constructs outside the subset: readable blocks" =>

:::moduleDocs
:::

The constructs outside the subset of Mojo that this specification covers.

This specification says nothing of a program outside the subset: it
neither accepts nor rejects it, since Mojo may accept it. Every exclusion
is temporary, since the goal is a specification of the whole of Mojo.
These constructs are outside the subset today.

- reversal or a private count of a range, an annotation naming the
  overloaded `range` on a range initializer or parameter, a call of
  `bounds` or a bare method name used as a value on a range.
- a `for` over anything other than a range, a list, an array, a view or a
  list iterator.
- some uses of a function of the program as a value: its name with `^`,
  a subscript, a field or a method, and the value of a function that has
  an overload, a `ref` parameter or a reference result (`thinValue`). Its
  bare name is the function as a value, and the target of an assignment
  is an immutable place;
- the overloads of a name that the subset does not resolve: of `print`,
  `len` or `range`, of a method that the language calls by an operator, a
  subscript, a test, a call of a value or a copy;
- a `List[…]` or an `Array[…]` whose name a struct of the program takes,
  since the struct takes no type arguments;
- a compile-time member of a value of a library type, such as the element
  type `xs.T` of a list or the flag `x.__unsafe_is_trivially_deinitable` of an integer.
- a use of a member of `List` whose types this specification does not
  define yet, such as `try_index` or `_storage`;
- a use of a member of an array that takes or gives a type this
  specification does not define yet, such as a writer, an iterator or a
  hasher, and of the private members of an array.

The last three and the uses of ranges need the types of the program.
See "Members and calls that the types find" and "Inference of range values".

Which repeated declarations Mojo takes as overloads, and which of them the
subset keeps, is the section "Overloads the subset keeps". A repeated
name that Mojo rejects as a redefinition is an error of the program that
validation reports, as `duplicate`.

Telling whether `print` and `range` are the standard library's needs the
names in scope: a variable, a parameter, a struct or a function named
`print` makes a `print` call a call of it, and one named `range` hides
the standard library's `range`. A destructor's body has `self` alone in scope. The rules
that need no types apply to the program as written, before inference
rewrites `p += e` and a `print` statement that is a call into other forms.

The program is outside the subset wherever one of these constructs stands, whatever
other error it has. The first construct in the order of the file is
reported, at the line where the statement that holds it starts, or for an
overload at the line of the `def` that repeats the name, as
`outside the subset: line N: MESSAGE`.

A range length depends on the state at the call. Only a request that
actually reaches a count above `Int.MAX` is outside the subset.

:::readable MojoGrimoire.Parse.outSelfOutside
*Definition: a construct found without its body.* A free function with
an `out` parameter named `self` (`outSelfOutside`) is outside the subset
at its declaration: it is the result under the name `self`.
:::

:::readable MojoGrimoire.Parse.funValue MojoGrimoire.Parse.thinValue
*Definition: a function as a value.* A name that no variable or
parameter in scope hides, and that a function of the program has, is that
function used as a value wherever it is the root of a place. A call of the
function is no such use, nor is the target of an assignment, where the
name denotes a declaration that may not change: validation rejects it as
an immutable place. The subset covers the value of a function that has no
overload, no `ref` parameter and no reference result (`thinValue`): such
a function's bare name is a value of its function type.
:::

:::readable MojoGrimoire.Parse.Place.outside MojoGrimoire.Parse.Place.outsideTarget MojoGrimoire.Parse.Expr.outside MojoGrimoire.Parse.Expr.listOutside
*Definition: constructs in an expression.* The first construct outside
the subset in an expression, in the order of its text, is a function of
the program used as the root
of a place, at any depth, also in the index of a place, but not one
called with type arguments, or the bare name
of a function whose value the subset does not cover. The bare name of
any other function is its value, which the subset covers, and so are the
callee and the arguments of a call of a value, which are walked in turn. The target of an
assignment is no such construct, since a name may be a function there and
the assignment is rejected as an immutable place; a field, a subscript or a
transfer of one is still walked. A quoted literal is no
such construct. A call of `range` is walked like any
other call, also inside a list construction. After the `*` of a list pattern
only a name or `_` is in the subset. $`\mathsf{List}[T](\ldots)`
of a function type $`T` with arguments is itself outside the subset.
:::

:::readable MojoGrimoire.Parse.foundIn MojoGrimoire.Parse.Stmt.outside MojoGrimoire.Parse.Stmt.blockOutside
*Definition: constructs in a block.* The statements are walked in the
order of the file, each before the statements it holds, and numbered so;
the walk stops at the first statement that holds a construct. A
$`\mathsf{var}~x` or $`\mathsf{ref}~x` brings $`x` into scope after its
initializer, for the rest of its block. The iterable of a `for`
is walked before the counter
enters scope, so a counter named `range` hides the
builtin only inside the loop. The target of an augmented assignment is walked as the
target of an assignment. A $`\mathsf{break}` or $`\mathsf{continue}`
statement holds no construct.
:::

:::readable MojoGrimoire.Parse.overloadOutside
*Definition: overloads outside the subset.* The declarations of a name
that are overloads (`overloads`) are outside the subset when the subset
does not resolve their calls (`resolvedName`). The first
such overload is the declaration, in the order of the file, that repeats
the name, reported at the line of its `def`; each name is decided once, at
its first repeat.
:::

:::readable MojoGrimoire.Parse.callsElement
*Definition: calls of an element.* $`e[i](\ldots)` calls a function value that
is an element, unless `e` names a generic function, whose instance it calls.
A field or a method after the call of an element is outside the subset.
:::

:::readable MojoGrimoire.Parse.programOutside MojoGrimoire.Parse.declaredOn MojoGrimoire.Parse.openVectorLine MojoGrimoire.Parse.comptimeLine
*Rule: programs with compile-time code.* A program has compile-time code when
it has the word `comptime`, calls `materialize` or `conforms_to`, declares a
constant, takes a parameter in brackets other than a type bounded by traits, or
names a vector type whose parameters are not written out, gives a generic
function a type with arguments of its own, `f[Optional[Int]]`, other than a list
or an array (`appliedArgumentLine`), or
has a default value that must be computed (`computedDefault`).
The word `comptime` as the name of a method, `s.comptime()`, is no such code.
The program that runs as it does (the section "Compile-time code") takes its
place, and the constructs outside the subset are looked for there, in the code
that is reached and in every declaration as it is checked. One is reported at
the line where the first compile-time code stands.
:::

:::readable MojoGrimoire.Parse.withLibrary MojoGrimoire.Parse.comptimeOutside MojoGrimoire.Parse.FunDecl.outside MojoGrimoire.Parse.outsideSubset MojoGrimoire.Parse.subsetProgram MojoGrimoire.Parse.parseSubset (pin := MojoGrimoire.Parse.Outside.first)
*Definition: constructs in a program.* The functions, methods,
initializers and destructors are walked in the order of the file, each
with its parameters in scope, and the first construct is reported at the
line recorded for its statement. A syntax error comes first, then a
`comptime match` or a type with cases that has parameters, and then an error in
the declaration of a type with cases. On the
same line an excluded type application takes priority, followed by
a free function with an `out` parameter named `self`, then an excluded
overload, then a
construct in a body. Within a body, a `for` over
an unsupported iterable is excluded at its header, before
its iterable or body even when they share the line. For other ties
in a body a construct found before inference takes precedence over
one found from the types (`typedOutsideSubset`).
The declarations of the questions about the build that the file imports
are added first. Those of the library that read the surroundings are part of the
program from the start too (`withLibrary`), and no construct in them is outside
the subset.
In the absence of an error or exclusion the result is the program
that `parse` gives, or, with compile-time code, the one that takes its place. The construct is reported as
`outside the subset: line N: MESSAGE`.
:::
```pins
MojoGrimoire.Parse.Outside.first 7009154487788037521

MojoGrimoire.Parse.outSelfOutside 7351217048723747789

MojoGrimoire.Parse.funValue 3356226731364401643

MojoGrimoire.Parse.Place.outside 12526623711203984748

MojoGrimoire.Parse.Place.outsideTarget 78009830472487898

MojoGrimoire.Parse.Expr.outside 7749988522168323341

MojoGrimoire.Parse.Expr.listOutside 1067039594136359739

MojoGrimoire.Parse.foundIn 7054470360210695873

MojoGrimoire.Parse.Stmt.outside 9887460361274812565

MojoGrimoire.Parse.Stmt.blockOutside 5430264108604047800

MojoGrimoire.Parse.overloadOutside 11534031461388295376

MojoGrimoire.Parse.FunDecl.outside 2021844802535477230

MojoGrimoire.Parse.outsideSubset 18421431253193000231

MojoGrimoire.Parse.parseSubset 12422654080193206142

MojoGrimoire.Parse.thinValue 15585397910767671890

MojoGrimoire.Parse.subsetProgram 16161431433735618040

MojoGrimoire.Parse.callsElement 14740220505460551548

MojoGrimoire.Parse.comptimeLine 9381169196631284270

MojoGrimoire.Parse.programOutside 12340784870431309186

MojoGrimoire.Parse.declaredOn 9930404161570259870

MojoGrimoire.Parse.comptimeOutside 13861553538426913615

MojoGrimoire.Parse.openVectorLine 14682276602277821403

MojoGrimoire.Parse.withLibrary 14273095416849669860
```
