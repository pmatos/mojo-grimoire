import VersoManual
import MojoGrimoire.Soundness.ScalarCall
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Executing a call statement" =>

:::moduleDocs (fingerprint := "11014069799785222397")
:::

A statement may call a function with scalar arguments and constructions, the standard library's `len` of an `Int` or of a list variable, or its `print` of values it writes. A call of a function evaluates its arguments, runs the body of the function with less fuel from its parameters, and destroys the value it gives back, `None`, an integer or a Boolean; `len` evaluates its argument and gives nothing back as a statement; `print` writes its arguments and gives `None`.

:::readable MojoGrimoire.Soundness.execCall (fingerprint := "1207191301959852408")
A call statement whose call, at every smaller fuel, discarded, gives nothing and overwrites the store for the variables, overwrites the store for its variables and keeps them.
:::

:::readable MojoGrimoire.Soundness.RunsStmt.call (fingerprint := "7284473425945937390")
A call statement whose call has a type, a call of a function that runs no code of a struct, of the standard library's `len` or of its `print`, and not a construction, therefore keeps the frame of the caller: each local variable still holds its cell, and that cell a value its variable allows, a scalar of the same type where a `mut` parameter changed it.
:::
