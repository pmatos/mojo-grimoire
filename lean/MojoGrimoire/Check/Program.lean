import MojoGrimoire.Check.Block
import MojoGrimoire.Check.Params
import MojoGrimoire.Check.Resolve
import MojoGrimoire.Check.Shape

/-!
The checking of whole programs: their declarations, and the body of every
function, method, initializer and destructor.

A program is accepted when its names are declared once, no initializer
of a `@fieldwise_init` struct repeats the one it synthesizes, no field named
`copy` redefines the method a copyable struct gives its values, its types are
those it declares, no struct lies on a cycle of fields that the fixed compiler
rejects, every function and method has parameters of the conventions its
kind allows, every operator method that inference calls takes as many
operands as its operator, every body is accepted, every field of a struct that declares `Copyable`
or `ImplicitlyCopyable` can be copied so, and it has a `main` that takes
nothing and returns nothing. The checker checks all of it in the type
phase, then checks every body in the flow phase, in the compiler's
order, and a rejection names the first error found, and where.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What checking a body gives: its missing return, if it can reach its end
where it must return a result, and what the instantiation phase records
in it (`InstEvent`). -/
abbrev BodyResult := Option CheckError × List InstEvent

/-- Rejects a list of names that holds a name twice. -/
def checkDistinct : List Name → Except CheckError Unit
  | [] => pure ()
  | x :: xs => if xs.contains x then throw (.duplicate x) else checkDistinct xs

/-- Checks the signature of the function `fd`: its parameters have distinct
names and declarable types, and its result is declarable or `None`. The
compiler resolves `main`'s signature so before it checks its shape. -/
def checkSignature (prog : Program) (fd : FunDecl) : Except CheckError Unit := do
  checkDistinct (fd.params.map (·.name))
  for prm in fd.params do
    unless validTy prog prm.ty do throw (typeError prog prm.ty)
  unless fd.result == .noneType || validTy prog fd.result do throw (typeError prog fd.result)

/-- Checks the fields of the struct `sd`, as the compiler does when it
resolves the struct's declaration: they have distinct names, no method has
the name of a field, its destructor has the shape of a destructor, and it
has declarable types. The destructor comes before the field types, since
the compiler reports a destructor's shape when it resolves the struct,
before it resolves a field's type (#364). Two methods of one name are not
checked here: `checkStruct` checks them with the struct's members. -/
def checkFieldDecls (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  checkDistinct (sd.fields.map (·.1))
  for fd in sd.methods do
    if (fieldTy sd fd.name).isSome then throw (.duplicate fd.name)
  checkDeinitDecls sd.name sd.deinitDecls
  for (_, t) in sd.fields do
    unless validTy prog t do throw (typeError prog t)

/-- Rejects a struct whose values a trait gives the method `copy` and that
has a field named `copy`: the compiler reports "invalid redefinition of
'copy'" where it resolves the struct, whether or not a value copies
anything. `Copyable`, `ImplicitlyCopyable` and `TrivialRegisterPassable`
give it, and `Movable` alone does not: a field named `copy` of such a
struct is the field that `p.copy()` calls, and has no `__call__` (#429). -/
def checkCopyField (sd : StructDecl) : Except CheckError Unit :=
  if sd.copying != .none && (fieldTy sd "copy").isSome then throw (.duplicate "copy")
  else pure ()

/-- Checks the signature and shape of the initializers `fds` of the struct
`s`, in their order: the compiler resolves them where it resolves the
struct's declaration, before the struct's other methods and every body.
The destructor declarations, which the parser keeps beside them for their
shapes, are not initializers and are checked by `checkDeinitDecls`. -/
def checkInitList (prog : Program) (s : Name) (fds : List FunDecl) : Except CheckError Unit :=
  for fd in fds.filter fun fd => fd.name != "__deinit__" && fd.name != "__del__" do
    checkInitShape s fd
    checkSignature prog fd

/-- Checks the initializers of the struct `sd`, the replaced ones and the
last, in the order they are declared. -/
def checkInitDecls (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  checkInitList prog sd.name sd.replacedInits
  checkInitList prog sd.name sd.init.toList

/-- Whether no declaration that the compiler resolves before the origin of
the function `f` has an error in its resolution (`resolvedBefore`): in a
function's, a method's or an initializer's parameters, conventions,
result and origin, or in a struct's fields. So a `read` `Int` or `Bool` in
an origin, which the compiler finds as it resolves `f`, is reported only
when none of those comes first (`checkOrigin`, #225). It is never so when
one of those structs declares no destructor and has a field of arrays on
a cycle that the fixed compiler rejects (`rejectedCycle`), which the
compiler reports as it resolves the struct (`resolveStruct`), nor in a program
that declares a struct named one of the names used while resolving signatures
(`resolutionPreludeNames`). -/
def resolvesBefore (prog : Program) (f : Option Name × Name) : Bool :=
  let (funs, structs, methods) := resolvedBefore prog f
  !prog.structs.any (fun sd => ("List" :: resolutionPreludeNames).contains sd.name) &&
  !structs.any (fun sd => !declaresDestructor sd &&
      sd.fields.any fun (_, t) => t matches .array .. && rejectedCycle prog sd.name t) &&
  funs.all (fun fd => ok do checkFunctionName fd; checkConventions fd.name fd.params; checkSignature prog fd; origin fd) &&
    structs.all (fun sd => ok (checkFieldDecls prog sd) &&
      sd.init.all fun fd => ok do checkInitShape sd.name fd; checkSignature prog fd) &&
    methods.all fun (s, fd) => ok do checkMethodShape s fd; checkSignature prog fd; origin fd
where
  ok (e : Except CheckError Unit) : Bool := e matches .ok _
  /-- Rejects an origin that the compiler rejects as it resolves the
  signature, before it reports a `read` `Int` or `Bool` in an origin: one
  that names no parameter, or a `mut` or `var` parameter of type `Int`,
  `Bool` or `None`. -/
  origin (fd : FunDecl) : Except CheckError Unit :=
    for o in fd.origin.getD [] do
      match fd.params.find? (·.name == o) with
      | none => throw (.invalidOrigin fd.name)
      | some prm =>
        if prm.ty.byValue && (prm.conv == .mutable || prm.conv == .owned) then
          throw (.invalidOrigin fd.name)

/-- Checks the body of the function `fd`: its parameters and result must
have declarable types, its origin must name parameters passed as locations,
and the body must be accepted. It is checked in the phase `phase`, and in
the flow phase up to the stage `stage`, with every temporary origin
argument in a place's index rejected when `strict` holds (`strictIndices`),
and the test of an `Int` or a list when `folds` does (`State.folds`).
When the body can
reach its end and the function returns a result, it gives the missing
return, which the flow phase reports before its other errors
(`checkFlow`); otherwise the state at the end is checked as at a
return. -/
def checkBody (prog : Program) (strict : Bool) (phase : Phase) (stage : Stage) (fd : FunDecl)
    (folds : Bool := false) (owner : Option (Option Name) := none) :
    Except CheckError BodyResult := do
  checkSignature prog fd
  checkOrigin prog fd (Thunk.mk fun _ => owner.any fun s => resolvesBefore prog (s, fd.name))
  let start : State :=
    { vars := bodyStates fd, live := true, stale := [], changes := [], phase,
      stage, strictIndices := strict, folds }
  let (missing, s) ← (do
      checkBlock prog fd fd.body
      if !(← get).live then return none
      if fd.result != Ty.noneType then return some (CheckError.missingReturn fd.name)
      checkExit prog
      return none).run start
  pure (missing, s.events)

/-- Checks a function. -/
def checkFun (prog : Program) (strict : Bool) (phase : Phase) (stage : Stage) (fd : FunDecl) :
    Except CheckError BodyResult := do
  checkFunctionName fd
  checkConventions fd.name fd.params
  checkBody prog strict phase stage fd (owner := some none)

/-- Checks a method of the struct `s`: an operator method takes as many
operands as its operator (`operatorMisfit`), which the compiler checks here,
once the bodies of the functions are checked, unless a body looked the
method up first and found it there (#231); its first parameter is `self`,
of the struct's type, with the convention `read`, `mut`, `var` or
`ref`. -/
def checkMethod (prog : Program) (strict : Bool) (phase : Phase) (stage : Stage) (s : Name)
    (fd : FunDecl) :
    Except CheckError BodyResult := do
  if let some err := operatorMisfit fd then throw err
  checkMethodShape s fd
  checkBody prog strict phase stage fd (owner := some (some s))

/-- Checks the initializer of the struct `s`: its first parameter is
`out self`, and it returns nothing. -/
def checkInit (prog : Program) (strict : Bool) (phase : Phase) (stage : Stage) (s : Name)
    (fd : FunDecl) :
    Except CheckError BodyResult := do
  checkInitShape s fd
  checkBody prog strict phase stage fd

/-- The struct that the elements of a list or an array of type `t` lead
to, under any number of lists and arrays; none for any other type. -/
def containerStruct : Ty → Option Name
  | .list u | .array u _ => match elemBase u with
    | .struct v => some v
    | _ => none
  | _ => none

/-- Whether `t` is a list or an array whose elements are lists or arrays
too. -/
def nestedContainer : Ty → Bool
  | .list (.list _) | .list (.array _ _) | .array (.list _) _ | .array (.array _ _) _ => true
  | _ => false

/-- Resolves the declaration of the struct `s`, as the compiler's first
pass does at its place in the source, or earlier, when a struct resolved
before it reaches it (#358). `started` holds the structs resolved or being
resolved, and `stack` those being resolved, innermost first. It gives
`started` with the structs resolved.

The struct's fields are checked first (`checkFieldDecls`), then that it
declares no destructor `__del__` twice, and then the
signature and shape of each of its initializers, in the order they are
declared (`checkInitShape`, `checkSignature`), which the compiler resolves
here too, even when another struct resolves this one early. Then that no
initializer repeats the one that `@fieldwise_init` synthesizes
(`repeatedFieldwise`, #449), which the compiler reports here too. Then, field by
field, a field that is a list or an array of a struct leads to that
struct, which is resolved now if it is not yet. A struct that declares no
destructor (`declaresDestructor`) gets one synthesized, which needs each
such field's type to be `Deinitable`: when its struct is still being
resolved, the field closes
a cycle, and is rejected there when it lies on a cycle that the fixed
compiler rejects (`rejectedCycle`); one whose cycles all have a field
through a list is accepted (D-0006). A struct that declares a destructor
goes on only through a field of lists or arrays of lists or
arrays, and is never rejected so. A field of a struct type leads nowhere
here. Lastly, a field named `copy` of a struct that a trait gives the
method `copy` clashes with it, `duplicate` (`checkCopyField`), which the
compiler reports at the end of the declaration, before its other methods'
signatures and every body. The fuel, one more than the program's structs,
never runs out, since each call resolves a struct not started yet; if it
did, the struct would be rejected, never accepted unchecked. -/
def resolveStruct (prog : Program) :
    Nat → List Name → List Name → Name → Except Rejection (List Name)
  | 0, _, _, s => throw ⟨s, .recursiveStruct s⟩
  | fuel + 1, stack, started, s =>
    if started.contains s then pure started else
    match findStruct prog s with
    | none => pure started
    | some sd => do
      (checkFieldDecls prog sd).mapError (⟨s, ·⟩)
      if (sd.methods.filter (·.name == "__del__")).length > 1 then
        throw ⟨s, .duplicate "__del__"⟩
      (checkInitDecls prog sd).mapError (⟨s, ·⟩)
      if repeatedFieldwise sd then throw ⟨s, .duplicate "__init__"⟩
      let synthesized := !declaresDestructor sd
      let mut started := s :: started
      for (_, t) in sd.fields do
        let some v := containerStruct t | continue
        unless synthesized || nestedContainer t do continue
        if !started.contains v then
          started ← resolveStruct prog fuel (s :: stack) started v
        else if synthesized && (s :: stack).contains v && rejectedCycle prog s t then
          throw ⟨s, .recursiveStruct s⟩
      (checkCopyField sd).mapError (⟨s, ·⟩)
      pure started

/-- The member `m` of the struct `sd` that has a body, with where it is
and its check in a phase, up to a stage: its initializer, its destructor,
checked with the single parameter `deinit self`, or a method; none for a
field. -/
def memberCheck (prog : Program) (strict : Bool) (sd : StructDecl) :
    Member → Option (Name × (Phase → Stage → Except CheckError BodyResult))
  | .init => sd.init.map fun fd =>
      (sd.name ++ ".__init__", fun ph st => checkInit prog strict ph st sd.name fd)
  | .deinit => sd.deinit.map fun body =>
      (sd.name ++ ".__deinit__", fun ph st =>
        checkBody prog strict ph st (deinitDecl sd.name body))
  | .method j => sd.methods[j]?.map fun fd =>
      (sd.name ++ "." ++ fd.name, fun ph st => checkMethod prog strict ph st sd.name fd)
  | .field _ => none

/-- Checks that every field of the struct `sd` can be copied as `sd`
declares its values are: at all for `Copyable`, implicitly for
`ImplicitlyCopyable`. The first field that cannot is the error, since the
compiler cannot synthesize the copy initializer from it (#164). With
`cycles`, a field on a cycle of fields that the fixed compiler rejects is
the error at its place too, as the pin reports it in the implicit copy
initializer that follows `__init__`. -/
def checkCopying (prog : Program) (sd : StructDecl) (cycles : Bool := false) :
    Except CheckError Unit :=
  for (f, t) in sd.fields do
    if cycles && rejectedCycle prog sd.name t then throw (.recursiveStruct sd.name)
    let ok := match sd.copying with
      | .none => true
      | .explicit => copyingOf prog t != Copying.none
      | .implicit => copyingOf prog t == Copying.implicit
    unless ok do throw (CheckError.uncopyableField sd.name f t)

/-- The result of the type phase's check of the body at `w`: its error,
located there, or its missing return, if any. -/
def located (w : Name) : Except CheckError BodyResult → Except Rejection (List Rejection)
  | .error e => throw ⟨w, e⟩
  | .ok (r, _) => pure (r.map (⟨w, ·⟩)).toList

/-- The name of the member that the checker visits for `m` in the struct
`sd`: its method's, `__init__` or `__deinit__`; none for a field. -/
def memberName (sd : StructDecl) : Member → Option Name
  | .field _ => none
  | .init => some "__init__"
  | .deinit => some "__deinit__"
  | .method j => sd.methods[j]?.map (·.name)

/-- The groups `gs` with the member `m` of the struct `sd` appended to the
group of its name, or to a new group at the end. -/
def addGroup (sd : StructDecl) (m : Member) (gs : List (Name × List Member)) :
    List (Name × List Member) :=
  match memberName sd m with
  | none => gs
  | some n =>
    if gs.any (fun p => p.1 == n) then
      gs.map fun p => if p.1 == n then (p.1, p.2 ++ [m]) else p
    else gs ++ [(n, [m])]

/-- The members of `ms` that the checker visits, in the order it visits them:
by name, each name's members in their order, the names in the order they
first appear. A field is no member here. So the compiler checks a name's
declarations together, and a redefinition of a method comes before the
bodies of the names that follow (#360). -/
def orderedMembers (sd : StructDecl) (ms : List Member) : List Member :=
  (ms.foldl (fun gs m => addGroup sd m gs) []).flatMap (·.2)

/-- The name of the method `m` of the struct `sd` when a method of that name
stands before it among the visited members `ms`, so that it redefines it;
none for a field, an initializer or a destructor, and for the first
declaration of its name. -/
def repeatedBefore (sd : StructDecl) (ms : List Member) (m : Member) : Option Name :=
  match m with
  | .field _ | .init | .deinit => none
  | .method _ =>
    match memberName sd m with
    | none => none
    | some n =>
      if (ms.takeWhile (· != m)).any (fun m' => memberName sd m' == some n) then some n
      else none

/-- Checks the struct `sd` in the type phase, as the compiler does once it
has checked every free function and every struct's own declaration, and
gives its missing returns: its members in the order the compiler visits
them (`orderedMembers`), a failure located at `S.m` for a member `m`, and
a method that redefines an earlier one of its name rejected there
(`repeatedBefore`), with the struct's members (#360). The copy initializer
that the compiler synthesizes is checked right after `__init__`, where an
implicit one also meets a cycle of fields that the fixed compiler rejects,
field by field. Otherwise a cycle comes after the last member, and then
the copy initializer when the struct declares no `__init__` (#164, #96 part
6). -/
def checkStruct (prog : Program) (strict : Bool) (sd : StructDecl) (ms : List Member) :
    Except Rejection (List Rejection) := do
  let atStruct (c : Except CheckError Unit) : Except Rejection Unit := c.mapError (⟨sd.name, ·⟩)
  let mut missing : List Rejection := []
  let ordered := orderedMembers sd ms
  for m in ordered do
    if let some n := repeatedBefore sd ordered m then throw ⟨sd.name, .duplicate n⟩
    if let some (where_, check) := memberCheck prog strict sd m then
      missing := missing ++ (← located where_ (check .type .ends))
    if m == .init then atStruct (checkCopying prog sd (sd.copying == .implicit))
  atStruct do
    for (_, t) in sd.fields do
      if rejectedCycle prog sd.name t then throw (.recursiveStruct sd.name)
  if sd.init.isNone then atStruct (checkCopying prog sd)
  pure missing

end MojoGrimoire.Check
