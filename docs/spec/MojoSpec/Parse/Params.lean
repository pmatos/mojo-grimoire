import VersoManual
import MojoGrimoire.Parse.Params
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The parameters of a function: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.conv MojoGrimoire.Parse.paramName MojoGrimoire.Parse.params
*Definition: parameters.*
$$`\begin{array}{lcl}
\mathit{param} & ::= & \mathit{conv}^?~{*}^?~x~(:~{*}^?~\mathit{type})^?~(=~e)^? \\
\mathit{conv} & ::= & \mathsf{imm} \mid \mathsf{mut} \mid \mathsf{var} \mid \mathsf{ref}~([\mathit{origin}^+])^? \mid \mathsf{out} \mid \mathsf{deinit}
\end{array}`

In `*a: *Ts`, the arguments for `*a` have the types that `*Ts` stands for; only a
parameter that takes any number of arguments has such a type.

`imm` is $`\mathsf{read}`, as is a parameter without a convention, and
`var` is $`\mathsf{owned}`. At the start of a parameter `read` is a
syntax error, and `imm`, `mut`, `out` and `deinit` each require a name
after them. Thus `mut: Int` lacks a name and `mut mut: Int` names a
mutable parameter `mut`. A parameter cannot be named `_`. The word
`owned` is no convention, so `owned xs: T` is a syntax error. A method's first input may omit its
type even when a result comes first. An `out` parameter may omit its type too:
it is the type of the struct in an initializer and `None` in any other
function. Any other parameter without a type gives
`invalidType`, even a later one that is named `self`, a parameter of a function or a nested one, `*xs` and `var **k`.
A parameter may have a default value
$`= e`, unless it is `mut` or `out`, and every parameter after one that has a default value has one
too; the program records the values with the function. The parameters of a
`lambda` may leave out their types.
`*xs: T` takes any number of arguments. A list of parameters has one `*` at most,
alone or before a name, and only keyword arguments fill the parameters after it.
`*xs` has no default value, is not `self`, and is `imm`, `mut` or `var`: `ref *xs`
and `out *xs` are syntax errors. `var **k: T` takes the arguments given by other names.
It is the last parameter and `var`, and has no default value.
:::

:::readable MojoGrimoire.Parse.refConv
*Rule: a reference with an origin.* In `ref [o] a: T` the origin says which
places a call may pass for `a`. The parameter is passed as `ref a: T` is, or as
`mut a: T` when $`o` is a parameter `[o: MutOrigin]`. The origin `_` says
nothing. An expression that is no place is an error there (`writtenOrigin`).
:::

:::readable MojoGrimoire.Parse.marker
*Rule: the markers.* A `/` after a parameter makes those before it
positional-only, and a `*` before one makes those after it keyword-only. A
parameter list has at most one of each, `/` first. It does not start with `/`
or end with `*`.
:::

:::readable MojoGrimoire.Parse.namesOwnSelf
*Rule: the type of `self` in a trait.* A method of the trait `K` may write `self: Self`, but not
`self: K`, which is `invalidSelf`: `K` names no type.
:::

```pins
MojoGrimoire.Parse.conv 14001180501247976811

MojoGrimoire.Parse.params 4461190844025557282

MojoGrimoire.Parse.refConv 7418547740799878558

MojoGrimoire.Parse.marker 7921185387501102432

MojoGrimoire.Parse.paramName 15947305709109362317

MojoGrimoire.Parse.namesOwnSelf 12662286995193547485
```
