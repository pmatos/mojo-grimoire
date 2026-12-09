import MojoGrimoire.Check.Block
import MojoGrimoire.Check.Cycle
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
checked here: `checkTypes` checks them once the struct is resolved. -/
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

The struct's fields are checked first (`checkFieldDecls`), then the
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

/-- Checks the struct `sd` in the type phase, as the compiler does once it
has checked the free functions, and gives its missing returns: its members
in their order `ms`, a failure located at `S.m` for a member `m`. The
copy initializer that the compiler synthesizes is checked right after
`__init__`, where an implicit one also meets a cycle of fields that the
fixed compiler rejects, field by field. Otherwise a cycle comes after the
last member, and then the copy initializer when the struct declares no
`__init__` (#164, #96 part 6). -/
def checkStruct (prog : Program) (strict : Bool) (sd : StructDecl) (ms : List Member) :
    Except Rejection (List Rejection) := do
  let atStruct (c : Except CheckError Unit) : Except Rejection Unit := c.mapError (⟨sd.name, ·⟩)
  let mut missing : List Rejection := []
  for m in ms do
    if let some (where_, check) := memberCheck prog strict sd m then
      missing := missing ++ (← located where_ (check .type .ends))
    if m == .init then atStruct (checkCopying prog sd (sd.copying == .implicit))
  atStruct do
    for (_, t) in sd.fields do
      if rejectedCycle prog sd.name t then throw (.recursiveStruct sd.name)
  if sd.init.isNone then atStruct (checkCopying prog sd)
  pure missing

/-- Checks a program in the type phase, in the compiler's order (#96 part
6): it is accepted, with the missing returns of its bodies, which the flow
phase reports, or rejected with the first error found and where it was
found. First, no struct has the name of another struct or of a function.
Then, in the order of the declarations, each free function, with `main`'s
signature, resolved and then of the shape that takes nothing and returns
nothing, before its conventions and its body,
and a function of the name of an earlier one, and each struct's own
declaration: resolved, unless a struct before it resolved it already
(`resolveStruct`), and then no two of its methods have one name. Last,
each struct in the order of the declarations (`checkStruct`). -/
def checkTypes (prog : Program) (strict : Bool) : Except Rejection (List Rejection) := do
  let structs := prog.structs.map (·.name)
  (checkDistinct structs).mapError (⟨"", ·⟩)
  if let some s := structs.find? fun s => (findFun prog s).isSome then
    throw ⟨"", .duplicate s⟩
  let mut missing : List Rejection := []
  let mut seen : List Name := []
  let mut declared : List (StructDecl × List Member) := []
  let mut started : List Name := []
  for d in prog.declOrder do
    match d with
    | .func i =>
      let some fd := prog.funs[i]? | continue
      if seen.contains fd.name then throw ⟨"", .duplicate fd.name⟩
      seen := fd.name :: seen
      if fd.name == "main" then
        (checkSignature prog fd).mapError (⟨"main", ·⟩)
        unless fd.params.isEmpty && fd.result == .noneType do throw ⟨"main", .noMain⟩
      missing := missing ++ (← located fd.name (checkFun prog strict .type .ends fd))
    | .struct i ms =>
      let some sd := prog.structs[i]? | continue
      started ← resolveStruct prog (prog.structs.length + 1) [] started sd.name
      (checkDistinct (sd.methods.map (·.name))).mapError (⟨sd.name, ·⟩)
      declared := (sd, ms) :: declared
  for (sd, ms) in declared.reverse do
    missing := missing ++ (← checkStruct prog strict sd ms)
  pure missing

/-- The bodies of the program `prog` in the order of its declarations in
the source, the free functions and the members of the structs
interleaved, as the compiler's pass manager visits them, each with where
it is and its check in the phase `ph`, up to a stage. -/
def declBodies (prog : Program) (strict : Bool) (ph : Phase) :
    List (Name × (Stage → Except CheckError BodyResult)) :=
  prog.declOrder.flatMap fun
    | .func i => (prog.funs[i]?.map fun fd => (fd.name, fun st => checkFun prog strict ph st fd)).toList
    | .struct i ms => match prog.structs[i]? with
      | some sd => ms.filterMap fun m => (memberCheck prog strict sd m).map fun (w, c) => (w, c ph)
      | none => []

/-- Checks a program in the flow phase, on a program that the type phase
accepts with the missing returns `missing`, in the order of the
compiler's pass manager (#96 part 5): first the missing return of the
first body in the order of the declarations that has one; then each body
in that order, the free functions and the members of the structs
interleaved (`declBodies`). In a body, a use and what the body leaves at
a return come in the order of the body, before a value that may not end
(`Stage`, #159): a body is checked through every stage, and when that
finds a value that may not end, again up to the stage of uses, whose
error comes first. A missing `main` comes after every error of the flow
phase. -/
def checkFlow (prog : Program) (strict : Bool) (missing : List Rejection) :
    Except Rejection Unit := do
  let bodies := declBodies prog strict .flow
  for (w, _) in bodies do
    if let some r := missing.find? (·.decl == w) then throw r
  for (w, check) in bodies do
    if let .error e := check .ends then
      if e matches .partiallyDestroyed _ then
        let _ ← (check .uses).mapError (⟨w, ·⟩)
      throw ⟨w, e⟩
  if (findFun prog "main").isNone then throw ⟨"", .noMain⟩

end MojoGrimoire.Check
