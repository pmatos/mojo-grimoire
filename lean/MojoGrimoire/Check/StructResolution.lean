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

/-- Whether the struct `sd` waits, while it is resolved, for the struct
that its field of type `t` reaches: `sd` synthesizes a fieldwise
initializer (`synthesizesFieldwise`), is `TrivialRegisterPassable`, or `t`
nests lists or arrays. -/
def waitsFor (prog : Program) (sd : StructDecl) (t : Ty) : Bool :=
  synthesizesFieldwise prog sd || sd.registerPassable || nestedContainer t

/-- Whether the struct `v` is register-passable: it declares
`TrivialRegisterPassable` or `RegisterPassable`. -/
def registerPassableStruct (prog : Program) (v : Name) : Bool :=
  match findStruct prog v with
  | some sd => sd.registerPassable || sd.conformances.contains "RegisterPassable"
  | none => false

/-- Whether the field of type `t` of the struct `sd`, which leads to the
struct `v` still being resolved, cannot move, so that the fieldwise
initializer that `sd` synthesizes cannot be: it leads to `v` not through a
list, and `v` is `sd` itself or one of the structs `pending` that wait for
`sd`. -/
def fieldwiseCycle (prog : Program) (sd : StructDecl) (pending : List Name) (t : Ty)
    (v : Name) : Bool :=
  synthesizesFieldwise prog sd && !throughList t && (v == sd.name || pending.contains v)

/-- Resolves the declaration of the struct `s`, as the compiler's first
pass does at its place in the source, or earlier, when a struct resolved
before it (#358), or a free function's signature before it (#359), reaches
it. `started` holds the structs resolved or being resolved, and `pending`
the chain of structs, each waiting for the next and the last for `s`,
whose synthesized members still wait for `s`. It gives `started` with the
structs resolved, and the structs left for later: those that a struct
that does not wait reaches while a chain waits, which the compiler
resolves once the chain is complete (`resolveRoot`).

Its conformances are checked first (`checkConformances`). Once its
fields have distinct names and no method has a field's name
(`checkFieldNames`), a `TrivialRegisterPassable` struct with a destructor
is rejected (`checkTrivialDestructor`, #217). The rest of the struct's
declaration is checked next (`checkFieldDecls`): its destructor, then
each of its initializers, in the order they are declared, which the
compiler resolves here too, even when another struct resolves this one
early, and then its field types (#882). Each initializer parameter
resolves the struct it reaches (`paramStruct`) before a repeated name
or a later error, and that struct waits for `s` and for `pending`. So the
structs reached up to the first local error are resolved before reporting
it (#769).

Then the fields, in two passes. First, each field that is a list or an
array of a struct leads to that struct, if it is not resolved yet. A
struct that declares no destructor (`declaresDestructor`) gets one
synthesized, which needs each such field's struct, and so does a struct
that synthesizes a fieldwise initializer (`synthesizesFieldwise`). Any
other struct that declares a destructor goes on only through a field of
lists or arrays of lists or arrays. When `s` waits for the struct reached
(`waitsFor`), that struct is resolved now, and waits for `s` and for
`pending`. Otherwise `s` is complete first: the struct is resolved now
when no struct waits for `s`, and is left for later when one does.
Second, field by field: a fieldwise initializer needs each field's type
to move, and a field that leads, not through a list, back to `s` or to a
struct of `pending` cannot, so it rejects `s`, `recursiveStruct`
(`fieldwiseCycle`); a field of a struct type that is not register-passable
(`registerPassableStruct`) resolves that struct now, when `s` synthesizes
a fieldwise initializer, and that struct waits for `s` and for `pending`.
Any other cycle of arrays or by value is rejected after the struct's
members (`checkStruct`), and any other cycle through a list is accepted.
After the fields, no initializer may repeat the one that
`@fieldwise_init` synthesizes (`repeatedFieldwise`, #449, #757). A
`TrivialRegisterPassable` struct with a field that is not register-passable
(`trivialMisfit`) gets no synthesized initializer, so the misfit is
`traitConformance` (#217). Lastly, a field named `copy` of a struct that a trait gives the
method `copy` clashes with it, `duplicate` (`checkCopyField`), which the
compiler reports at the end of the declaration, before its other methods'
signatures and every body. The fuel, one more than the program's structs,
never runs out, since each call resolves a struct not started yet; if it
did, the struct would be rejected, never accepted unchecked. -/
def resolveStruct (prog : Program) :
    Nat → List Name → List Name → Name → Except Rejection (List Name × List Name)
  | 0, _, _, s => throw ⟨s, .recursiveStruct s⟩
  | fuel + 1, pending, started, s =>
    if started.contains s then pure (started, []) else
    match findStruct prog s with
    | none => pure (started, [])
    | some sd => do
      (checkConformances sd).mapError (⟨s, ·⟩)
      (checkTrivialDestructor sd).mapError (⟨s, ·⟩)
      let checks := checkFieldDecls prog sd
      let chain := pending ++ [s]
      let mut started := s :: started
      let mut later : List Name := []
      for v in checks.reached do
        let (st, l) ← resolveStruct prog fuel chain started v
        started := st
        later := later ++ l
      checks.result.mapError (⟨s, ·⟩)
      let synthesized := !declaresDestructor sd
      let fieldwise := synthesizesFieldwise prog sd
      for (_, t) in sd.fields do
        let some v := containerStruct t | continue
        if started.contains v || !(synthesized || fieldwise || nestedContainer t) then continue
        if waitsFor prog sd t || pending.isEmpty then
          let (st, l) ← resolveStruct prog fuel (if waitsFor prog sd t then chain else [])
            started v
          started := st
          later := later ++ l
        else later := later ++ [v]
      for (_, t) in sd.fields do
        match containerStruct t, t with
        | some v, _ =>
          if fieldwiseCycle prog sd pending t v then throw ⟨s, .recursiveStruct s⟩
        | none, .struct v =>
          if fieldwise && !started.contains v && !registerPassableStruct prog v then
            let (st, l) ← resolveStruct prog fuel chain started v
            started := st
            later := later ++ l
        | none, _ => pure ()
      let misfit := trivialMisfit prog sd
      if repeatedFieldwise sd && !misfit then throw ⟨s, .duplicate "__init__"⟩
      if misfit then throw ⟨s, .traitConformance s trivialTrait⟩
      (checkCopyField sd).mapError (⟨s, ·⟩)
      pure (started, later)

/-- Resolves the declaration of the struct `s` with no struct waiting for
it (`resolveStruct`), then each struct left for later that is not
resolved yet, in turn, the same way. -/
def resolveRoot (prog : Program) : Nat → List Name → Name → Except Rejection (List Name)
  | 0, _, s => throw ⟨s, .recursiveStruct s⟩
  | fuel + 1, started, s => do
    let (started, later) ← resolveStruct prog (fuel + 1) [] started s
    later.foldlM (fun st v => resolveRoot prog fuel st v) started

end MojoGrimoire.Check
