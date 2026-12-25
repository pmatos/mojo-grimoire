import VersoManual
import MojoGrimoire.Parse.Writers
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Parse.Writers`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The writers of structs: readable blocks" =>

:::moduleDocs
:::

How a value of a struct that declares `Writable` is written.

:::readable MojoGrimoire.Parse.defaultBody MojoGrimoire.Parse.writerDecl MojoGrimoire.Parse.withDefault MojoGrimoire.Parse.withWriters
*Rule: `Writable`'s default.* A struct that declares `Writable` and has no
`write_to` of its own takes `Writable`'s, which writes the struct's name
as its file gives it, with the values of its parameters if it has any, then, in parentheses and separated by `, `, each field's name, `=` and
the field's text: a String without quotes, a struct as it writes itself.
So with `struct In(Writable)` holding `n` and `struct S(Writable)` holding
`a: Int`, `b: Bool`, `s: String` and `i: In`, `print(S(1, True, "x",
In(2)))` writes `S(a=1, b=True, s=x, i=In(n=2))`, and an empty struct
writes `S()`. The name, the parentheses, each field's name, each `=` and each
`, ` are pieces of their own, and the fields write theirs between them, one by
one. A type with cases writes its name, a dot, the name of the case and
what the case holds. Its writer calls its `write_to` when that fits `Writable`'s,
and otherwise writes the default: a struct whose `write_to` raises is
written as if it had none. A struct with a field that cannot be written may be
declared, and Mojo rejects a program that runs a function which writes one so.

A struct may have a `write_to` that does not fit, such as one with one more
parameter. The default is then a method of the struct too, one more overload of
the name, and `print` runs the default (`withDefault`). The same holds of
`write_repr_to` and of the `__hash__` of `Hashable`:

```
struct A(Writable):
    def __init__(out self): pass
    def write_to(self, mut w: Some[Writer], n: Int): w.write("a")

def main():
    var s = String()
    A().write_to(s)        # the default, "A()"
    A().write_to(s, 1)     # the struct's own, "a"
```

When the own method takes the same arguments and has another result or a
`mut self`, a call that fits both is `ambiguousCall`. When it differs only in
that it raises, each call runs the default (`Check.displaces`). A field with the
name of one of these methods is `duplicate`.
:::

```pins
MojoGrimoire.Parse.defaultBody 13637142637908549536

MojoGrimoire.Parse.writerDecl 4829435759674802833

MojoGrimoire.Parse.withWriters 17111894097876365022

MojoGrimoire.Parse.withDefault 6906939044708868177
```
