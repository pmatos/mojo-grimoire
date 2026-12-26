import VersoManual
import MojoGrimoire.Check.LiteralConvert
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Check.LiteralConvert` (ADR-2026-11-15-2030). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Literals converted where they stand: readable blocks" =>

:::moduleDocs
:::

A literal that initializes a value of a type expected where it stands, in
a declaration, a typed discard, an assignment or a `return`, has its elements converted one
at a time, in order.

:::readable MojoGrimoire.Check.literalElemTarget
The elements of a literal that initializes a $`\mathsf{List}[u]` or an
$`\mathsf{Array}[u, n]` convert to $`u`. Those of a literal that
initializes an $`\mathsf{Int}` convert to $`\mathsf{Int}`. A literal
initializes no value of any other type.
:::

:::readable MojoGrimoire.Check.copyElems MojoGrimoire.Check.typeElem
*Definition: building a literal.* Once its elements convert, a literal is
built, which copies each element that is a place, or that a call returns a
reference to. The index of a subscript `r[i]` among the elements converts
to the getter's parameter before it is copied.
:::

:::readable MojoGrimoire.Check.convertElems
*Rule: the elements of a literal, one at a time.* Each element $`e_i` of
$`[e_1, \ldots, e_n]` is typed and converted to $`u` before $`e_{i+1}`
is typed: an element whose type does not convert is a type mismatch, and
no later element's error comes first. A function of the program named as
an element converts as a named function does. A subscript `r[i]` of a
struct that has a setter, whose getter other operations call late, is read
at once here, so an error of copying `i` comes before $`e_{i+1}`'s. A
literal among the
elements converts its own elements to the type that its own element type
gives, and is then built, so with a `c` that cannot be copied implicitly,
`[[c], nope]` reports that copy. A pointer, or a struct with one, made with its type written before it, as in
`[Pointer[T, o](to=x)]`, is no literal. Where $`u` takes no literal, or is an array of another length, it
fits no initializer of $`u` once its own elements are typed, before the
next element is.
:::

:::readable MojoGrimoire.Check.convertLiteral
The rule applies to a literal whose type is expected: one that has a
type, or that initializes an $`\mathsf{Int}`. A literal with no type
expected takes its type from its elements instead. The conversion leaves
no trace: once every element converts, the literal itself is checked
whole, and its own length then.
Where it stands, a literal of which a list or an array type is expected
builds each literal
among its elements in its turn, so what such an inner literal reads is
read when it is built, before a later element changes it.
:::

```pins
MojoGrimoire.Check.literalElemTarget 3599433349874621404

MojoGrimoire.Check.copyElems 5331574213430962377

MojoGrimoire.Check.typeElem 7378542649510810284

MojoGrimoire.Check.convertElems 15317319096573575061

MojoGrimoire.Check.convertLiteral 10517175925728964256
```
