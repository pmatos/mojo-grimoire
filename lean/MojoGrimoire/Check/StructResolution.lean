import MojoGrimoire.Check.FreeFunctions
import MojoGrimoire.Check.Traits
import MojoGrimoire.Check.Operators
import MojoGrimoire.Check.Resolve
import MojoGrimoire.Check.Decorators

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
that repeats it (`repeatedFieldwise`), subject to the field checks below. -/
def synthesizesFieldwise (sd : StructDecl) : Bool :=
  sd.fieldwiseInit && !repeatedFieldwise sd

/-- Whether the struct `sd` waits, while it is resolved, for every struct
that its fields reach: it synthesizes a fieldwise initializer
(`synthesizesFieldwise`) or is register-passable. -/
def waitingStruct (sd : StructDecl) : Bool :=
  synthesizesFieldwise sd || passedInRegisters sd

mutual
/-- Checks the type `u` within the type `t` of a field of the struct `sd`
from left to right, as the compiler does: each struct named in it has its
conformances resolved, which rejects that struct (#1394), and a name that
names no type rejects `sd` (`nameError`, an element type of a list or an
array being a type argument, `param`); in a function type each parameter's type comes
before its name, which rejects `sd` when it repeats an earlier one, and the
parameters before the result. -/
def checkTyNames (prog : Program) (sd : StructDecl) (t : Ty) (param : Bool := false) :
    Ty → Except Rejection Unit
  | .struct v =>
    match findStruct prog v, nameError prog param v with
    | some fd, none => (checkConformances prog fd).mapError (⟨v, ·⟩)
    | _, some err => throw ⟨sd.name, err⟩
    | none, none => unless Ty.struct v == errorTy prog || (dataStruct prog v).isSome do throw ⟨sd.name, typeError prog t⟩
  | .listIter (.struct "$text") _ | .listIter (.struct "C text") _ => pure ()
  | .list u | .listIter u _ | .array u _ => checkTyNames prog sd t true u
  | .fn ps r effect => do
    if isIndexInvalid ps effect then throw ⟨sd.name, .invalidType r⟩
    if (appliedGeneric? r).isSome then if let some err := annotationErrorIn prog param (.fn ps r effect) then throw ⟨sd.name, err⟩
    checkParamNames prog sd t [] ps
    checkTyNames prog sd t false r
  | .num _ | .bool | .str _ | .string | .noneType | .unknown => pure ()

/-- Checks the parameters `ps` of a function type within the type `t` of a
field of the struct `sd` (`checkTyNames`), given the names `seen` of the
parameters before them. -/
def checkParamNames (prog : Program) (sd : StructDecl) (t : Ty) (seen : List Name) :
    FnParams → Except Rejection Unit
  | .nil => pure ()
  | .cons x _ u ps => do
    checkTyNames prog sd t false u
    match typeParamName? x with
    | some x =>
      if seen.contains x then throw ⟨sd.name, .duplicate x⟩
      checkParamNames prog sd t (x :: seen) ps
    | none => checkParamNames prog sd t seen ps
end

/-- The structs resolved or being resolved, `started`, and the structs
left for later (`queue`): the structs that one struct's fields reach,
left together, in the order they were left. -/
structure Resolution where
  started : List Name
  queue : List (List Name)

/-- The structs among the arguments of a type of tuples, optional values or
dictionaries, `t`, under any number of lists and arrays, and among those of
the arguments that are such types. Whether a value of `t` can be copied or
moved depends on them, so what names `t` resolves them (#1597). The fuel is
one more than the program's structs, since each such type holds smaller ones. -/
def argumentStructs (prog : Program) : Nat → Ty → List Name
  | 0, _ => []
  | fuel + 1, t => match elemBase t with
    | .struct s => if !isAppliedName s then [] else
      ((findStruct prog s).elim [] (·.fields)).flatMap fun (_, u) => match elemBase u with
        | .struct v => if isAppliedName v then argumentStructs prog fuel u else [v]
        | _ => []
    | _ => []

/-- The first origin in the type `t` of a field of the struct `sd` that is no
origin parameter of `sd`, such as `o` where it is `Self.o` (#1822). -/
def unknownOrigin? (prog : Program) (sd : StructDecl) (t : Ty) : Option Name :=
  (originParts t).findSome? fun p =>
    (originName? p.root).filter fun x => !(refOrigins prog sd.name).any (·.1 == x)

/-- Checks that each field of the struct `sd` has a declarable type, in
order, each first for parameter order, then from left to right
(`checkTyNames`): the conformances of the
structs it names, its unknown names and its repeated parameter names, in
the order they are written, an origin that is no parameter of the struct
(`unknownOrigin?`) or that it may not change where the type needs one it may
(`narrowedError?`), and then any other type that no field may
have (#1394), but the type of `None` for an element of a tuple, a trait among them: "struct fields do not support trait
types" (#1333). Resolve a struct under two or more lists or arrays here,
before the next field, with the current chain of waiting structs (#1406),
and so the structs of `argumentStructs`. -/
def checkFieldTypes (prog : Program) (sd : StructDecl)
    (resolve : Resolution → Name → Except Rejection Resolution) (initial : Resolution) :
    Except Rejection Resolution := do
  let mut r := initial
  for (_, t) in sd.fields do
    if badParamOrder t || leavesOrigin t then throw ⟨sd.name, .invalidType t⟩
    checkTyNames prog sd t false t
    if let some x := unknownOrigin? prog sd t then throw ⟨sd.name, .unknownVariable x⟩
    if let some e := narrowedError? prog [] t then throw ⟨sd.name, e⟩
    unless validTy prog t (isAppliedName sd.name) || (t == .noneType && isTupleName sd.name) do throw ⟨sd.name, typeError prog t⟩
    if isTraitTy prog t then throw ⟨sd.name, .invalidType t⟩
    if !isAppliedName sd.name && (unprovenType? prog t).isSome then throw ⟨sd.name, typeArgumentMismatch⟩
    if nestedContainer t then
      if let some v := containerStruct t then
        r ← resolve r v
    unless isAppliedName sd.name do
      for v in argumentStructs prog (prog.structs.length + 1) t do
        r ← resolve r v
  pure r

/-- A bound on how many structs are ever left for later: one per field of
each struct, and one more. -/
def queueBound (prog : Program) : Nat :=
  prog.structs.foldl (fun n sd => n + sd.fields.length) 1

/-- A struct waiting for another declaration. Only a wait through a
parameter keeps the owner's initializer active (#1407). -/
structure PendingStruct where
  name : Name
  inInit : Bool

/-- Check a field while synthesizing the fieldwise initializer. An array
leading back without a list rejects its own struct, and so does an `Optional` of a
struct that waits. A by-value field
needs its non-register-passable struct resolved, and reaching an active
initializer again rejects that initializer's owner instead (#1407).
Return the struct to resolve, if any. -/
def fieldwiseCycle (prog : Program) (s : Name) (pending : List PendingStruct) (t : Ty) :
    Except Rejection (Option Name) := do
  if let .struct v := t then
    if isOptionalName v then
      if let some (_, .list (.struct w)) := (findStruct prog v).bind (·.fields.head?) then
        if w == s || pending.any (·.name == w) then throw ⟨s, .recursiveStruct s⟩
    if registerPassableStruct prog v then return none
    if pending.any (fun p => p.name == v && p.inInit) then
      throw ⟨v, .recursiveStruct v⟩
    return some v
  if let some v := containerStruct t then
    if !throughList t && (v == s || pending.any (·.name == v)) then
      throw ⟨s, .recursiveStruct s⟩
  return none

/-- Resolves the declaration of the struct `s`, as the compiler's first
pass does at its place in the source, or earlier, when a struct resolved
before it (#358), or a free function's signature before it (#359), reaches
it. `started` holds the structs resolved or being resolved, and `pending`
the chain of structs waiting for `s`, most recent first, each waiting
through an initializer parameter or a field (`PendingStruct`); `deferred` holds when `s` is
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
it (#769). A field of nested lists or arrays resolves its element struct
while checking that field's type, before the next type (#1406).

Then the fields, in two passes. First, each field that is a list or an
array of a struct leads to that struct, if it is not resolved yet. A
struct that declares no destructor (`declaresDestructor`) gets one
synthesized, which needs each such field's struct, and so does a struct
that synthesizes a fieldwise initializer (`synthesizesFieldwise`) or
declares a register trait. Any other struct that declares a destructor
has already resolved the nested containers and needs nothing more.
When `s` waits for the struct reached (`waitingStruct`), that struct is
resolved now, and waits for `s` and for
`pending`. Otherwise `s` is complete first: it goes on to the structs
its fields reach after its own checks below, together (`after`).
Each field must satisfy the register trait its struct declares
(`checkRegisterField`), after resolving that field's container element
and before going on to the next field (#1402). A direct struct field
needs only its declared traits here. Then each field's values must be ones that
the struct can destroy (`checkFieldEnds`, #2051).
Second, a struct whose only field is of its own type has a fieldwise
initializer like the one that copies or moves, `duplicate`. Then, field by field, a synthesized fieldwise initializer needs each
field to move (`fieldwiseCycle`). An array leading back without a list
to `s` or to a waiting struct rejects `s`. A direct field of a struct
type that is not register-passable resolves that struct now. If the
struct is waiting through an initializer parameter, this re-enters its
initializer and rejects that struct, `recursiveStruct` (#1407).
Any other cycle of arrays or by value is rejected after the struct's
members (`checkStruct`), and any other cycle through a list is accepted.
After the fields, no initializer may repeat the one that
`@fieldwise_init` synthesizes (`repeatedFieldwise`, #449, #757).
Lastly, a field named `copy` of a struct that a trait gives the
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
    Nat → List PendingStruct → Bool → Resolution → Name → Except Rejection Resolution
  | 0, _, _, _, s => throw ⟨s, .recursiveStruct s⟩
  | fuel + 1, pending, deferred, r, s =>
    if r.started.contains s then pure r else
    match findStruct prog s with
    | none => pure r
    | some sd => do
      (checkConformances prog sd).mapError (⟨s, ·⟩)
      (checkTrivialDestructor sd).mapError (⟨s, ·⟩)
      let checks := checkFieldDecls prog sd
      let defers := deferred || !pending.isEmpty
      let mut r := { r with started := s :: r.started }
      for v in checks.reached do
        r ← resolveStruct prog fuel (⟨s, true⟩ :: pending) true r v
      checks.result.mapError (⟨s, ·⟩)
      let chain := ⟨s, false⟩ :: pending
      r ← checkFieldTypes prog sd (resolveStruct prog fuel chain true) r
      let synthesized := !declaresDestructor sd
      let mut after : List Name := []
      for (_, t) in sd.fields do
        match t with
        | .list (.struct v) | .array (.struct v) _ =>
          if waitingStruct sd then r ← resolveStruct prog fuel chain true r v
          else if synthesized && !r.started.contains v then after := after ++ [v]
        | _ => pure ()
        (checkRegisterField prog sd t).mapError (⟨s, ·⟩)
      (checkFieldEnds prog sd).mapError (⟨s, ·⟩)
      if synthesizesFieldwise sd then
        if sd.fields.map (·.2) == [.struct s] then throw ⟨s, .duplicate "__init__"⟩
        for (_, t) in sd.fields do
          if let some v ← fieldwiseCycle prog s pending t then
            r ← resolveStruct prog fuel chain true r v
      if repeatedFieldwise (prog.withOwnInits sd) then throw ⟨s, .duplicate "__init__"⟩
      (checkCopyField sd).mapError (⟨s, ·⟩)
      (allDecorators prog (if sd.trait then .trait else if prog.cases.any (·.name == s) then .caseType else .struct) s).mapError (⟨s, ·⟩)
      let mut held : List (List Name) := []
      if !defers && !waitingStruct sd then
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
