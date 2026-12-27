import VersoManual
import MojoGrimoire.Parse.WriterCalls
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls that write" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.isWriter MojoGrimoire.Parse.writesTo MojoGrimoire.Parse.reprWrite MojoGrimoire.Parse.writingCall MojoGrimoire.Parse.TyEnv.earlyCall
*Rule: calls that write.* Let $`w` be a place whose type conforms to `Writer`.
`w.write(a, b)` writes the values of $`a` and $`b` to $`w`, `w.write_string(t)`
a text, `x.write_to(w)` the value of $`x` as `print` writes it, and
`x.write_repr_to(w)` what `repr(x)` gives. Each needs values that can be
written. A method named without a call, `s.write(v.m)`, fits neither form of the `write` of a String (`noMatchingMethod`).
A call that returns a reference to a writer is such a place. A struct's own method of the name comes first, but a parameter of type
`Some[Writer]` has the methods that `Writer` promises and no others. Each call
is one of the operations that write, which differ in how often a `String` is given the
text (the section on writers in the chapter on execution). `d.keys()`, `d.values()` and `d.items()` are no such calls and
make an iterator (`TyEnv.entriesCall?`), as do `d.take_items()` (`TyEnv.takenEntries?`), `s.codepoints()` and the other methods that give the parts of a text
(`TyEnv.textIterator?`), and `d.fromkeys(ks, v)` makes a dictionary (`TyEnv.fromKeys?`).
`s.as_ref()` points to the first element of a view (`TyEnv.viewReference?`), and `c^.deinit_with(f)` with a closure is
a function of its own (`TyEnv.closureEnd?`).
:::

:::readable MojoGrimoire.Parse.misfitWrite?
*Rule: a wrong call of `write_to`.* `write_to` and `write_repr_to` take one argument, `writer`, `mut`: another number of
arguments is `arityMismatch`, and a place that is no writer `typeMismatch`. When the
argument fits and $`x` holds what cannot be written, as a list of values with no text, the
call is `violatedConstraint`.
:::

```pins
MojoGrimoire.Parse.misfitWrite? 10528507204348377315

MojoGrimoire.Parse.isWriter 16898343086913091754

MojoGrimoire.Parse.writesTo 2612152518303476561

MojoGrimoire.Parse.TyEnv.earlyCall 8326932781269779197

MojoGrimoire.Parse.reprWrite 10549058313634072267

MojoGrimoire.Parse.writingCall 7552016541281477806
```
