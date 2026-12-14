import MojoGrimoire.Check.FreeFunctions
import MojoGrimoire.Check.Traits
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Resolve

/-!
The resolution of a struct's declaration: what Mojo reports as it
resolves the struct, at its place in the source or earlier, from a
struct or a free function's signature that reaches it, and the cycles of
fields that it rejects there.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the struct `sd` synthesizes the initializer that
`@fieldwise_init` gives: it is `@fieldwise_init`, declares no initializer
that repeats it (`repeatedFieldwise`), and is no `TrivialRegisterPassable`
struct with a field that is not register-passable (`trivialMisfit`). -/
def synthesizesFieldwise (prog : Program) (sd : StructDecl) : Bool :=
  sd.fieldwiseInit && !repeatedFieldwise sd && !trivialMisfit prog sd

/-- The struct `sd` as the parent of the struct that its field of type `t`
reaches: its synthesized members wait for that struct when `sd`
synthesizes a fieldwise initializer (`synthesizesFieldwise`), is
`TrivialRegisterPassable`, or `t` nests lists or arrays; none otherwise. -/
def pendingThrough (prog : Program) (sd : StructDecl) (t : Ty) : Option Name :=
  if synthesizesFieldwise prog sd || sd.registerPassable || nestedContainer t then some sd.name
  else none

/-- Whether the field of type `t` of the struct `sd`, which leads to the
struct `v` still being resolved, cannot move, so that the fieldwise
initializer that `sd` synthesizes cannot be: it leads to `v` not through a
list, and `v` is `sd` itself or the `parent` that waits for `sd`. -/
def fieldwiseCycle (prog : Program) (sd : StructDecl) (parent : Option Name) (t : Ty)
    (v : Name) : Bool :=
  synthesizesFieldwise prog sd && !throughList t && (v == sd.name || parent == some v)

/-- Resolves the declaration of the struct `s`, as the compiler's first
pass does at its place in the source, or earlier, when a struct resolved
before it (#358), or a free function's signature before it (#359), reaches
it. `started` holds the structs resolved or being resolved, and `parent`
the struct whose field reached `s`, when that struct's own synthesized
members still wait for `s`. It gives `started` with the structs
resolved.

Its conformances are checked first (`checkConformances`). Once its
fields have distinct names and no method has a field's name
(`checkFieldNames`), a `TrivialRegisterPassable` struct with a destructor
is rejected (`checkTrivialDestructor`, #217). The rest of the struct's
declaration is checked next (`checkFieldDecls`): its destructor, then
each of its initializers, in the order they are declared, which the
compiler resolves here too, even when another struct resolves this one
early, and then its field types (#882). Each initializer parameter
resolves the struct it reaches (`paramStruct`) before a repeated name
or a later error. So the structs reached up to the first local error
are resolved before reporting it (#769). Then, field by
field, a field that is a list or an array of a struct leads to that
struct, which is resolved now if it is not yet. A struct that declares no
destructor (`declaresDestructor`) gets one synthesized, which needs each
such field's struct to be resolved, and so does a struct that synthesizes
a fieldwise initializer (`synthesizesFieldwise`), which needs them too. Any other struct
that declares a destructor goes on only through a field of lists or arrays
of lists or arrays. A field of a struct type leads nowhere here. The struct reached waits for
`s` when `s` synthesizes a fieldwise initializer, is
`TrivialRegisterPassable`, or the field nests lists or arrays
(`pendingThrough`). That initializer needs each field's type to
move: a field that leads, not through a list, back to the struct itself or
to a `parent` that waits for it cannot, and is rejected there,
`recursiveStruct` (`fieldwiseCycle`). Any other
cycle of arrays is rejected after the struct's members (`checkStruct`),
and a cycle through a list, or a dependency through an initializer
parameter, is accepted. After resolving the fields, no initializer may repeat the one
that `@fieldwise_init` synthesizes (`repeatedFieldwise`, #449, #757). A
`TrivialRegisterPassable` struct with a field that is not register-passable
(`trivialMisfit`) gets no synthesized initializer, so the misfit is
`traitConformance` (#217). Lastly, a field named `copy` of a struct that a trait gives the
method `copy` clashes with it, `duplicate` (`checkCopyField`), which the
compiler reports at the end of the declaration, before its other methods'
signatures and every body. The fuel, one more than the program's structs,
never runs out, since each call resolves a struct not started yet; if it
did, the struct would be rejected, never accepted unchecked. -/
def resolveStruct (prog : Program) :
    Nat → Option Name → List Name → Name → Except Rejection (List Name)
  | 0, _, _, s => throw ⟨s, .recursiveStruct s⟩
  | fuel + 1, parent, started, s =>
    if started.contains s then pure started else
    match findStruct prog s with
    | none => pure started
    | some sd => do
      (checkConformances sd).mapError (⟨s, ·⟩)
      (checkTrivialDestructor sd).mapError (⟨s, ·⟩)
      let checks := checkFieldDecls prog sd
      let mut started := s :: started
      for v in checks.reached do
        started ← resolveStruct prog fuel none started v
      checks.result.mapError (⟨s, ·⟩)
      let synthesized := !declaresDestructor sd
      for (_, t) in sd.fields do
        let some v := containerStruct t | continue
        if started.contains v then
          if fieldwiseCycle prog sd parent t v then throw ⟨s, .recursiveStruct s⟩
        else if synthesized || synthesizesFieldwise prog sd || nestedContainer t then
          started ← resolveStruct prog fuel (pendingThrough prog sd t) started v
      let misfit := trivialMisfit prog sd
      if repeatedFieldwise sd && !misfit then throw ⟨s, .duplicate "__init__"⟩
      if misfit then throw ⟨s, .traitConformance s trivialTrait⟩
      (checkCopyField sd).mapError (⟨s, ·⟩)
      pure started

end MojoGrimoire.Check
