import VersoManual
import MojoGrimoire.Check.ElaborationDropArgStep
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The argument step" =>

:::moduleDocs (fingerprint := "1304908708831102951")
:::

An argument of a call tracks a wrapping of it. A place is passed as a place, a literal of `Int`s is checked with its elements wrapped, another list literal is passed as a value where its wrapping is, and any other argument is passed as a value. Only a place passed `mut` or `ref` needs a premise: where it goes through the element of an `Int`, its indices are checked again with every check on, and that check must track at the wrapping.

:::readable MojoGrimoire.Check.TypeCleanup.tracks_passValue MojoGrimoire.Check.TypeCleanup.nestedInt_relates MojoGrimoire.Check.TypeCleanup.intLit_same (fingerprint := "2314752843612266019")
Passing a value tracks itself. A literal of `Int`s reads late what its one element reads, and nothing of a literal of any other length, at the literal and its wrapping alike. As an argument, a literal of `Int`s of any length but 1 is checked as it is as a value, up to how a misfit is reported.
:::

:::readable MojoGrimoire.Check.TypeCleanup.intList_tracks MojoGrimoire.Check.TypeCleanup.checkArg_step (fingerprint := "4079544071859933523")
A literal of `Int`s argument tracks the literal of its elements' wrappings. So an argument of a call tracks a wrapping of it, with the places it is read from the same once erased and the same marks, given that, for a place passed `mut` or `ref`, the check of its indices again with every check on, where it goes through the element of an `Int`, tracks too.
:::
