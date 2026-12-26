import VersoManual
import MojoGrimoire.Parse.WriteTo
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.WriteTo`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Writer and hasher parameters" =>

:::moduleDocs
:::

How a function takes a writer or a hasher of any type.

:::readable MojoGrimoire.Parse.writerTy MojoGrimoire.Parse.hasherTy MojoGrimoire.Parse.someName MojoGrimoire.Parse.someBounds? MojoGrimoire.Parse.someType MojoGrimoire.Parse.atSomeFunction MojoGrimoire.Parse.bodyTokens MojoGrimoire.Parse.writerParams MojoGrimoire.Parse.writersInside
*Definition: `Writer` and `Hasher` parameters.* A parameter's type may be `Some[K]`, a
value of some type that conforms to the trait `K`, or `Some[K & L]`, to both.
The type is then that of a type parameter that only the argument gives, by the
rules of the chapter on compile-time code. `K` may be a function type, as in
`Some[def(Int) -> Int]`: a value that can be called so. `Writer` and `Hasher` are read in
another way when they stand alone. A parameter of type `Some[Writer]` takes any
place whose type conforms to `Writer`. Its own type is one that conforms to
`Writer` and has nothing else: the body can write to it and pass it on as a
writer, and cannot compare it, copy it, or use what a `String` has beyond a
writer. So is one whose type is a type parameter bounded by `Writer` alone, as
in `def write_to[W: Writer](self, mut w: W)`, when that is the only type
parameter, only one parameter has it, no `var` parameter does and the body does not name it. Such a function is not generic, since what
a write does depends on the value of the writer alone. In a method `write_to` or
`write_repr_to` the type may be named only in a call such as `h[W](w)` here, since
what `print` gives it is a writer of the library, or as the type of a parameter of a
function in the body, which then takes any writer too. A function with two
parameters of the type `W` is generic, so that both arguments have one type.
In the same way a parameter with the trait `Hasher` is a hasher, in a file
that imports that name, and `Hasher` stands beside no second trait here.
:::

```pins
MojoGrimoire.Parse.writerTy 14406583199326503476

MojoGrimoire.Parse.someType 12509894592795209638

MojoGrimoire.Parse.writerParams 2329712086690476546

MojoGrimoire.Parse.hasherTy 15286642799775457487

MojoGrimoire.Parse.someName 1817167378236917004

MojoGrimoire.Parse.someBounds? 11181826372684200456

MojoGrimoire.Parse.atSomeFunction 1487817860888985142

MojoGrimoire.Parse.bodyTokens 15282353389131283626

MojoGrimoire.Parse.writersInside 12951934047621635983
```
