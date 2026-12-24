import VersoManual
import MojoGrimoire.Parse.Keywords
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders
`MojoGrimoire.Parse.Keywords` (ADR-2026-11-15-2030). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Calls with arguments given by keyword: readable blocks" =>

:::moduleDocs
:::

A call that gives an argument by keyword, or whose callee has a keyword-only
parameter, passes its arguments as binding tells.

:::readable MojoGrimoire.Parse.Bound MojoGrimoire.Parse.bindTo MojoGrimoire.Parse.Bound.ofCall MojoGrimoire.Parse.TyEnv.knownArg
*Rule: binding and overloads.* Among overloads, those that the arguments do not
bind to are dropped, and the types of the arguments that the call gives, and of
the default values that it uses, rank the others. When none is left, no declaration matches; when several fit equally
well, the call is ambiguous. A candidate whose `*xs` stands for several parameters
is ranked with all of them.
:::

:::readable MojoGrimoire.Parse.Early MojoGrimoire.Parse.TyEnv.early MojoGrimoire.Parse.outOfTurn MojoGrimoire.Parse.boundTo
*Rule: the order of evaluation.* The calls nested in the arguments and the
temporaries that the arguments make run in the order of the text. Every later
step goes in the order of the parameters, those that stand for `*xs` before the
others: conversions, copies, the getters of
late subscripts, reads and transfers. The two orders differ only where some
argument has an effect before those later steps. Default values come after the
arguments that the call gives and after their conversions, and die before
them. In `f(b=1)`, where `1` converts to the type of `b`, the default value of
`a` is made after the conversion.
:::

:::readable MojoGrimoire.Parse.valueFormals MojoGrimoire.Parse.fieldFormals MojoGrimoire.Parse.bindsValue MojoGrimoire.Parse.bindValueCall
*Rule: a call of a function value.* It binds its arguments to the parameters
that the type of the value gives, with their names, kinds and default values,
and not to those of the function that the value holds.
:::

:::readable MojoGrimoire.Parse.TyEnv.library?
*Rule: a call of the standard library.* It binds its arguments to the names that
the library gives its parameters, and they run in the order of the text.
The number that `enumerate` starts with keeps its name.
:::

:::readable MojoGrimoire.Parse.withoutStop
*Rule: a search to the end.* `None` as the position where a search in a list stops
is the end of the list, as if it were not given.
:::

:::readable MojoGrimoire.Parse.pathCallee MojoGrimoire.Parse.bindCall MojoGrimoire.Parse.bindMethod MojoGrimoire.Parse.bindReceiver
*Rule: the calls that bind.* A call of a function, a construction, a call of a
method on a value or on its struct, and a call of a function value bind their
arguments. So does `Codepoint.from_u32(n)`. A method called on its struct takes its receiver as an argument like
any other, by position or as `self=x`. A static method called on a value is
called on the value's struct, once the value is found. Static and other methods
of one name compete in the same call. A construction of a vector takes no
argument by name but `fill`. `Pointer(to=p)` makes a pointer to `p`, unless the
program gives the name `Pointer` another meaning. A call that writes to a file
writes one text (`writeText?`, `printToFile`). A call of a library's function on
paths that is given a place of the type `String` runs its form for texts. The stack trace of an
error (`stackTraceSource`) is a function of the error.
`Allocation(unsafe_owned_ptr=p, layout=l)` takes memory back, and the other owners of memory
have such forms too (`keyedOwner`). The arguments of a method that only gives a pointer
are calls with no effect.
A call of a variable whose `__call__` takes
`*xs` or `**k` is a call of that method, and so is a call of any other value of
such a struct that gives an argument by name or leaves one out.
:::

```pins
MojoGrimoire.Parse.valueFormals 6668176122797691294

MojoGrimoire.Parse.Bound 16240598620702269294

MojoGrimoire.Parse.bindTo 9018829401255772328

MojoGrimoire.Parse.Bound.ofCall 8079788377375426644

MojoGrimoire.Parse.TyEnv.knownArg 3009530537281282232

MojoGrimoire.Parse.Early 5097854831169754708

MojoGrimoire.Parse.TyEnv.early 15874115344438793858

MojoGrimoire.Parse.outOfTurn 8579287735111861619

MojoGrimoire.Parse.boundTo 8413639262114859384

MojoGrimoire.Parse.bindCall 11988029375486892639

MojoGrimoire.Parse.TyEnv.library? 3976439413761649294

MojoGrimoire.Parse.bindMethod 10242193289071648597

MojoGrimoire.Parse.fieldFormals 12124479058673480172

MojoGrimoire.Parse.bindsValue 5527565460325080314

MojoGrimoire.Parse.bindValueCall 3425837097351954175

MojoGrimoire.Parse.bindReceiver 3262679153101725356

MojoGrimoire.Parse.withoutStop 5907309224225002979

MojoGrimoire.Parse.pathCallee 18265186450101834812
```
