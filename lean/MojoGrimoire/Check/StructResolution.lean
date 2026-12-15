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

/-- Whether the struct `sd` is register-passable: it declares
`TrivialRegisterPassable` or `RegisterPassable`. -/
def passedInRegisters (sd : StructDecl) : Bool :=
  sd.registerPassable || sd.conformances.contains "RegisterPassable"

/-- Whether the struct `v` is register-passable (`passedInRegisters`). -/
def registerPassableStruct (prog : Program) (v : Name) : Bool :=
  (findStruct prog v).any passedInRegisters

/-- Whether the struct `sd` waits, while it is resolved, for every struct
that its fields reach: it synthesizes a fieldwise initializer
(`synthesizesFieldwise`) or is register-passable. -/
def waitingStruct (prog : Program) (sd : StructDecl) : Bool :=
  synthesizesFieldwise prog sd || passedInRegisters sd

mutual
/-- Checks the type `u` within the type `t` of a field of the struct `sd`
from left to right, as the compiler does: each struct named in it has its
conformances resolved, which rejects that struct (#1394), and a name that
names no type rejects `sd`; in a function type each parameter's type comes
before its name, which rejects `sd` when it repeats an earlier one, and the
parameters before the result. -/
def checkTyNames (prog : Program) (sd : StructDecl) (t : Ty) : Ty → Except Rejection Unit
  | .struct v =>
    match findStruct prog v with
    | some fd => (checkConformances fd).mapError (⟨v, ·⟩)
    | none => throw ⟨sd.name, (typeNameError prog (.struct v)).getD (typeError prog t)⟩
  | .list u | .array u _ => checkTyNames prog sd t u
  | .fn ps r _ => do
    checkParamNames prog sd t [] ps
    checkTyNames prog sd t r
  | .int | .bool | .str | .noneType | .unknown => pure ()

/-- Checks the parameters `ps` of a function type within the type `t` of a
field of the struct `sd` (`checkTyNames`), given the names `seen` of the
parameters before them. -/
def checkParamNames (prog : Program) (sd : StructDecl) (t : Ty) (seen : List Name) :
    FnParams → Except Rejection Unit
  | .nil => pure ()
  | .cons x _ u ps => do
    checkTyNames prog sd t u
    match x with
    | some x =>
      if seen.contains x then throw ⟨sd.name, .duplicate x⟩
      checkParamNames prog sd t (x :: seen) ps
    | none => checkParamNames prog sd t seen ps
end

/-- Checks that each field of the struct `sd` has a declarable type, in
order, each first for parameter order, then from left to right
(`checkTyNames`): the conformances of the
structs it names, its unknown names and its repeated parameter names, in
the order they are written, and then any other type that no field may
have (#1394). -/
def checkFieldTypes (prog : Program) (sd : StructDecl) : Except Rejection Unit := do
  for (_, t) in sd.fields do
    if badParamOrder t then throw ⟨sd.name, .invalidType t⟩
    checkTyNames prog sd t t
    unless validTy prog t do throw ⟨sd.name, typeError prog t⟩

/-- The structs resolved or being resolved, `started`, and the structs
left for later (`queue`): the structs that one struct's fields reach,
left together, in the order they were left. -/
structure Resolution where
  started : List Name
  queue : List (List Name)

/-- A bound on how many structs are ever left for later: one per field of
each struct, and one more. -/
def queueBound (prog : Program) : Nat :=
  prog.structs.foldl (fun n sd => n + sd.fields.length) 1

/-- Whether the struct `sd` waits, while it is resolved, for the struct
that its field of type `t` reaches: `sd` waits for every struct its
fields reach (`waitingStruct`), or `t` nests lists or arrays. -/
def waitsFor (prog : Program) (sd : StructDecl) (t : Ty) : Bool :=
  waitingStruct prog sd || nestedContainer t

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
whose synthesized members still wait for `s`; `deferred` holds when `s` is
resolved early, from a queue, for a struct still being resolved. It gives
the resolution with the structs it resolves and those it leaves for
later.

Its conformances are checked first (`checkConformances`). Once its
fields have distinct names and no method has a field's name
(`checkFieldNames`), a `TrivialRegisterPassable` struct with a destructor
is rejected (`checkTrivialDestructor`, #217). The rest of the struct's
declaration is checked next (`checkFieldDecls`): its destructor, then
each of its initializers, in the order they are declared, which the
compiler resolves here too, even when another struct resolves this one
early, and then its field types (`checkFieldTypes`, #882). Each initializer parameter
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
`pending`. Otherwise `s` is complete first: it goes on to the structs
its fields reach after its own checks below, together (`after`).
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
signatures and every body.

Then the queue (#1394). `s` is free when `pending` is empty and
`deferred` does not hold. A group skips its structs resolved by the time
it is taken. A free `s` that is no waiting struct (`waitingStruct`)
first takes each group queued so far: it resolves the group's first
struct, not free, and holds the rest back (`held`). A free `s` then
resolves the structs of `after`, in order, each free; any other `s` puts
them at the end of the queue as one group. A free `s` then takes groups
until the queue is empty, resolving each group's first struct free and
putting the rest back at the end of the queue, as the compiler does once
a chain of waiting structs is complete. Last, it resolves the rests it
held, the last held first, each struct in order and free. The fuel, one more than the program's structs,
never runs out, since each call resolves a struct not started yet; if it
did, the struct would be rejected, never accepted unchecked. -/
def resolveStruct (prog : Program) :
    Nat → List Name → Bool → Resolution → Name → Except Rejection Resolution
  | 0, _, _, _, s => throw ⟨s, .recursiveStruct s⟩
  | fuel + 1, pending, deferred, r, s =>
    if r.started.contains s then pure r else
    match findStruct prog s with
    | none => pure r
    | some sd => do
      (checkConformances sd).mapError (⟨s, ·⟩)
      (checkTrivialDestructor sd).mapError (⟨s, ·⟩)
      let checks := checkFieldDecls prog sd
      let chain := pending ++ [s]
      let defers := deferred || !pending.isEmpty
      let mut r := { r with started := s :: r.started }
      for v in checks.reached do
        r ← resolveStruct prog fuel chain true r v
      checks.result.mapError (⟨s, ·⟩)
      checkFieldTypes prog sd
      let synthesized := !declaresDestructor sd
      let fieldwise := synthesizesFieldwise prog sd
      let mut after : List Name := []
      for (_, t) in sd.fields do
        let some v := containerStruct t | continue
        if r.started.contains v || !(synthesized || fieldwise || nestedContainer t) then continue
        if waitsFor prog sd t then r ← resolveStruct prog fuel chain true r v
        else after := after ++ [v]
      for (_, t) in sd.fields do
        match containerStruct t, t with
        | some v, _ =>
          if fieldwiseCycle prog sd pending t v then throw ⟨s, .recursiveStruct s⟩
        | none, .struct v =>
          if fieldwise && !registerPassableStruct prog v then
            r ← resolveStruct prog fuel chain true r v
        | none, _ => pure ()
      let misfit := trivialMisfit prog sd
      if repeatedFieldwise sd && !misfit then throw ⟨s, .duplicate "__init__"⟩
      if misfit then throw ⟨s, .traitConformance s trivialTrait⟩
      (checkCopyField sd).mapError (⟨s, ·⟩)
      let mut held : List (List Name) := []
      if !defers && !waitingStruct prog sd then
        let queued := r.queue
        r := { r with queue := [] }
        for b in queued do
          if let v :: more := b.dropWhile r.started.contains then
            r ← resolveStruct prog fuel [] true r v
            unless more.isEmpty do held := more :: held
      if defers then
        unless after.isEmpty do r := { r with queue := r.queue ++ [after] }
      else
        for v in after do
          r ← resolveStruct prog fuel [] false r v
      if !defers then
        for _ in List.range (queueBound prog) do
          match r.queue with
          | [] => break
          | b :: rest =>
            match b.dropWhile r.started.contains with
            | [] => r := { r with queue := rest }
            | v :: more =>
              r ← resolveStruct prog fuel [] false { r with queue := rest } v
              unless more.isEmpty do r := { r with queue := r.queue ++ [more] }
        for g in held do
          for v in g do
            r ← resolveStruct prog fuel [] false r v
      pure r

/-- Resolves the declaration of the struct `s` with no struct waiting for
it (`resolveStruct`), from the structs `started` already resolved or being
resolved, and gives them with those it resolves. -/
def resolveRoot (prog : Program) (fuel : Nat) (started : List Name) (s : Name) :
    Except Rejection (List Name) := do
  pure (← resolveStruct prog fuel [] false ⟨started, []⟩ s).started

end MojoGrimoire.Check
