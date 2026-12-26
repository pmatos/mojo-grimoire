import MojoGrimoire.Check.AnyOrigins
import MojoGrimoire.Check.LoopReplay
import MojoGrimoire.Check.Declarations
import MojoGrimoire.Check.Evaluated
import MojoGrimoire.Check.Overloads
import MojoGrimoire.Check.Params
import MojoGrimoire.Check.Resolve
import MojoGrimoire.Check.RivalInits
import MojoGrimoire.Check.Traits
import MojoGrimoire.Core.StaticMethods

/-!
The checking of whole programs: their declarations, and the body of every
function, method, initializer and destructor.

A program is accepted when its names are declared once, no initializer
of a `@fieldwise_init` struct repeats the one it synthesizes, no field named
`copy` redefines the method a copyable struct gives its values, no
initializer repeats the signature of another, its types are
those it declares, no struct lies on a cycle of fields that the compiler
rejects, every function and method has parameters of the conventions its
kind allows, every operator method that inference calls takes as many
operands as its operator, every body is accepted, every field of a struct that declares `Copyable`
or `ImplicitlyCopyable` can be copied so, every struct that declares
`TrivialRegisterPassable` has register-passable fields and no destructor,
and it has a `main` that takes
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

/-- Whether no declaration that the compiler resolves before the origin of
the function `f` has an error in its resolution (`resolvedBefore`): in a
function's, a method's or an initializer's parameters, conventions,
result and origin, or in a struct's fields, its destructor or its last
initializer: an error in an earlier initializer, or two initializers of
one signature, does not come first. So a register-passable
origin, which the compiler finds as it resolves `f`, is reported only
when none of those comes first (`checkOrigin`, #225). A cycle of arrays
does not come first: the compiler rejects it after the struct's members
(`checkStruct`). -/
def resolvesBefore (prog : Program) (f : Option Name × Name) : Bool :=
  let (funs, structs, methods) := resolvedBefore prog f
  funs.all (fun fd => ok do checkFunctionName fd; checkConventions fd.name fd.params; checkSignature prog fd; origin fd) &&
    structs.all (fun sd => ok (checkFieldNames sd) && ok (checkDeinitDecls prog sd.name sd.deinitDecls) &&
      sd.fields.all (fun (_, t) => validTy prog t (isAppliedName sd.name)) &&
      sd.init.all fun fd => ok do checkInitShape sd.name fd; checkSignature prog fd (isAppliedName sd.name)) &&
    methods.all fun (s, fd) => ok do
      checkMethodShape s fd ((findStruct prog s).any (·.statics.contains fd.name))
      checkSignature prog fd (isAppliedName s); origin fd
where
  ok (e : Except CheckError Unit) : Bool := e matches .ok _
  /-- Only an origin naming no parameter can preempt this error. Another
  register-passable origin gives the same error, so two such origins
  must not suppress each other. -/
  origin (fd : FunDecl) : Except CheckError Unit :=
    match fd.originNames.find? fun o => !untrackedResults.contains o && !fd.params.any (·.name == o) with
    | some o => throw (originNameError prog fd o)
    | none => pure ()

/-- The `read` parameters of `fd` that are passed in registers (`inRegister`): a copy
of the argument, which is there even in a handler that no error reaches (#1918). -/
def registerParams (prog : Program) (fd : FunDecl) : List Name :=
  (fd.params.filter fun prm => prm.conv == .read && inRegister prog prm.ty).map (·.name)

mutual
/-- Whether the statement `s` holds a `for` whose pattern raises an error where none may be
raised (`unraisedName`). -/
def Stmt.unraised : Stmt → Bool
  | .decl x .. => x.startsWith unraisedName
  | .ifElse _ a b => blockUnraised a || blockUnraised b
  | .whileLoop _ body => blockUnraised body
  | _ => false

/-- `Stmt.unraised` for a statement of the block `b`. -/
def blockUnraised : List Stmt → Bool
  | [] => false
  | s :: rest => Stmt.unraised s || blockUnraised rest
end

/-- Checks the body of the function `fd`: its parameters and result must
have declarable types, its origin must name parameters passed as locations,
and the body must be accepted. It is checked in the phase `phase`, and in
the flow phase up to the stage `stage`, from the structs that the
declarations resolve in their order (`resolved`, `State.resolved`), which
a caller that checks many bodies finds once (#880).
When the body has a
`break` or a `continue` outside any loop that can be reached, it gives
that error (`notInLoop`, #276); otherwise, when it can reach its end and
the function returns a result, it gives the missing return, and then `raisingCall` for
a `for` that raises where it may not (`blockUnraised`). The flow phase
reports either before its other errors (`checkFlow`). The type phase then checks the
body at `place` of a function that the compiler evaluates itself (`checkEvaluated`).
An `@unavailable` function has no body to check. `held` is as for `checkSignature`. Otherwise the state
at the end is checked as at a return. -/
def checkBody (prog : Program) (_strict : Bool) (phase : Phase) (stage : Stage) (fd : FunDecl)
    (owner : Option (Option Name) := none)
    (resolved : List Name := resolvedInOrder prog) (place : Name := fd.name) (held := false) :
    Except CheckError BodyResult := do
  checkSignature prog fd held
  checkOrigin prog fd (Thunk.mk fun _ => owner.any fun s => resolvesBefore prog (s, fd.name))
    (owner.join.elim fd.name (· ++ "." ++ fd.name))
  if isUnavailable prog place then return (none, [])
  let start : State :=
    { vars := bodyStates prog fd ++ openStates prog fd, live := true, stale := [], changes := .empty, phase,
      stage, resolved, raises := fd.raises.written, kept := registerParams prog fd }
  let (missing, s) ← (do
      checkBlock prog fd fd.body
      if let some k := exitOutside fd.body then return some (CheckError.notInLoop k.keyword)
      if !(← get).live then return none
      if fd.result != Ty.noneType || fd.origin.isSome then return some (CheckError.missingReturn fd.name)
      checkExit prog
      return none).run start
  let missing := missing <|> if phase == .flow && blockUnraised fd.body then some CheckError.raisingCall else none
  if phase == .type then
    checkMoves prog fd
    checkEvaluated prog place fd missing.isSome
  pure (missing, s.events)

/-- Checks a function. An instance of a generic function is not checked
again: its function was checked against its bounds, which its type
arguments meet (#1333). -/
def checkFun (prog : Program) (strict : Bool) (phase : Phase) (stage : Stage) (fd : FunDecl)
    (resolved : List Name := resolvedInOrder prog) :
    Except CheckError BodyResult := do
  if isInstance prog fd.name then return (none, [])
  checkFunctionName fd
  checkConventions fd.name fd.params
  unless (refOrigins prog fd.name).isEmpty && !specialFunction fd.name do
    checkSignature prog fd
    refsPresent prog fd.name fd
    checkSpecialFunction fd
  checkBody prog strict phase stage fd (owner := some none) (resolved := resolved)

/-- Checks a method of the struct `s`: its signature (`methodHead`),
which the compiler resolves here, once the bodies of the functions are
checked, unless a body looked the method up first and found its error
there (#231): its parameters and result have types, its origin is
accepted, its first input has the struct's type, with the convention
`read`, `mut`, `var`, `ref` or `deinit`, and an operator method takes as
many operands as its operator and meets its result requirement.
Then its body, and then that the language knows its decorators (`unknownDecorators`). -/
def checkMethod (prog : Program) (strict : Bool) (phase : Phase) (stage : Stage) (s : Name)
    (fd : FunDecl) (resolved : List Name := resolvedInOrder prog) :
    Except CheckError BodyResult := do
  methodHead prog s fd (Thunk.mk fun _ => resolvesBefore prog (some s, fd.name))
  let result ← checkBody prog strict phase stage fd (owner := some (some s)) (resolved := resolved)
    (place := methodCallee s fd.name) (held := isAppliedName s)
  unknownDecorators prog .method (s ++ "." ++ fd.name)
  pure result

/-- Checks the initializer of the struct `s`: its first parameter is
`out self`, and it returns nothing. -/
def checkInit (prog : Program) (strict : Bool) (phase : Phase) (stage : Stage) (s : Name)
    (fd : FunDecl) (resolved : List Name := resolvedInOrder prog) :
    Except CheckError BodyResult := do
  checkInitShape s fd
  checkBody prog strict phase stage fd (resolved := resolved) (place := methodCallee s fd.name) (held := isAppliedName s)

/-- The member `m` of the struct `sd` that has a body, with where it is
and its check in a phase, up to a stage: its initializer, its destructor,
checked with the single parameter `deinit self`, or a method; none for a
field. A method that a trait requires, whose body is `...`, has its
signature checked alone (#1333), as is every method of an archetype; the
instance of a generic method is not checked again, as an instance of a
generic function is not (`isInstance`). A method that is an
initializer (`initName`) is checked as one. -/
def memberCheck (prog : Program) (strict : Bool) (sd : StructDecl) (resolved : List Name) :
    Member → Option (Name × (Phase → Stage → Except CheckError BodyResult))
  | .init => sd.init.map fun fd =>
      (sd.name ++ ".__init__", fun ph st => checkInit prog strict ph st sd.name fd resolved)
  | .deinit => sd.deinit.map fun body =>
      (sd.name ++ ".__deinit__", fun ph st =>
        checkBody prog strict ph st (ownDeinit prog sd.name body) (resolved := resolved))
  | .method j => sd.methods[j]?.map fun fd =>
      if isInstance prog fd.name then (sd.name ++ "." ++ fd.name, fun _ _ => pure (none, []))
      else if (sd.trait || sd.archetype) && sd.requires fd then
        (sd.name ++ "." ++ fd.name, fun _ _ => do
          if initName fd.name then checkInitShape sd.name fd
          else methodSignature prog sd.name fd (Thunk.mk fun _ => resolvesBefore prog (some sd.name, fd.name))
          pure (none, []))
      else if initName fd.name then
        (sd.name ++ "." ++ fd.name, fun ph st => checkInit prog strict ph st sd.name fd resolved)
      else (sd.name ++ "." ++ fd.name, fun ph st => checkMethod prog strict ph st sd.name fd resolved)
  | .field _ => none

/-- Checks that every field of the struct `sd` can be copied as `sd`
declares its values are: at all for `Copyable`, implicitly for
`ImplicitlyCopyable`, unless `sd` has a copy initializer of its own. The first field that cannot is the error, since the
compiler cannot synthesize the copy initializer from it (#164). A field
that can be copied but leads to a cycle of fields that the compiler
rejects when it is copied is the error at its place too, located at the
struct on the cycle that the compiler names (`copyCycle`). One that only a claim
makes copyable (`Markers.claimed`) is checked as declared. -/
def checkCopying (prog : Program) (sd : StructDecl) :
    Except Rejection Unit :=
  for (f, t) in if sd.copyInit.isNone then sd.fields else [] do
    let copies := copyingOf prog (heldBy f t)
    let ok := sd.copyInit.isSome || (prog.markers.lookup sd.name).any (·.claimed) || match sd.copying with
      | .none => true
      | .explicit => copies != Copying.none
      | .implicit => copies == Copying.implicit
    unless ok do throw ⟨sd.name, CheckError.uncopyableField sd.name f t⟩
    if sd.copying != .none then
      if let some v := copyCycle prog t then throw ⟨v, .recursiveStruct v⟩

/-- The result of the type phase's check of the body at `w`: its error,
located there, or its missing return, if any. A rejected cycle of fields
that a copy in the body finds is located at the struct on it, as the
compiler reports it (#1417). -/
def located (w : Name) : Except CheckError BodyResult → Except Rejection (List Rejection)
  | .error (.recursiveStruct v) => throw ⟨v, .recursiveStruct v⟩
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
none for a field, an initializer or a destructor, which may stand among the
methods too when the program names it (#2051), and for the first
declaration of its name. A malformed repeat resolves its own
signature before any redefinition, so a bad type precedes a wrong
operand count, and both precede a redefinition (#215, #1128). -/
def repeatedBefore (sd : StructDecl) (ms : List Member) (m : Member) : Option Name :=
  match m with
  | .field _ | .init | .deinit => none
  | .method j =>
    if sd.methods[j]?.any (repeatMisfit sd.name · (sd.staticAt j)) then none else
    match memberName sd m with
    | none | some "__deinit__" => none
    | some n =>
      if (ms.takeWhile (· != m)).any (fun m' => memberName sd m' == some n) then some n
      else none

/-- Checks the struct `sd` in the type phase, as the compiler does once it
has checked every free function and every struct's own declaration, and
gives its missing returns: its members in the order the compiler visits
them (`orderedMembers`), a failure located at `S.m` for a member `m`, and
a method that redefines an earlier one of its name rejected there
(`repeatedBefore`), with the struct's members (#360). The required strict
order of a Comparable struct is checked after the source methods and
before any supplied comparison uses it (#194). A trait holds no field:
its first is `invalidType` (#1333). A field whose type names a pointer to any origin is the error where it
stands among the members (`anyField`, #1822). The copy initializer
that the compiler synthesizes is checked right after `__init__`, where a
field that holds an `ImplicitlyCopyable` struct by value also meets the
cycle that the search for trivial copies finds (`copyCycle`), field by
field, as it does in the copy initializer of a struct with no `__init__`. Otherwise a cycle that a field leads to comes after the
last member, located at the struct on it that the compiler names
(`deinitCycle`), even when `sd` is not on it (#1394), and then
the copy initializer when the struct declares no `__init__` (#164, #96 part
6), and then a cycle through a struct that declares `__deinit__`, which
the search for trivial moves finds (`cycleThrough`, #1401), and then a field
that a move of the struct cannot move (`checkFieldMoves`, #2051). A Comparable
struct with no supplied comparison has its strict order checked last. -/
def checkStruct (prog : Program) (strict : Bool) (sd : StructDecl) (ms : List Member)
    (resolved : List Name := resolvedInOrder prog) :
    Except Rejection (List Rejection) := do
  let atStruct (c : Except CheckError Unit) : Except Rejection Unit := c.mapError (⟨sd.name, ·⟩)
  if sd.trait then
    if let some (_, t) := sd.fields.head? then throw ⟨sd.name, .invalidType t⟩
  let mut missing : List Rejection := []
  let ordered := orderedMembers sd ms
  for m in ordered do
    atStruct (checkFieldsBefore sd ms m)
    atStruct (if suppliedMethod sd m then checkComparable prog sd else pure ())
    if let some n := repeatedBefore sd ordered m then repeatedMethod prog sd.name n
    if let some (where_, check) := memberCheck prog strict sd resolved m then
      missing := missing ++ (← located where_ (check .type .ends))
    if m == .init then checkCopying prog sd
  if let some t := anyField sd ms then throw ⟨sd.name, .invalidType t⟩
  for (_, t) in sd.fields do
    if let some v := deinitCycle prog sd t then throw ⟨v, .recursiveStruct v⟩
  if sd.init.isNone then checkCopying prog sd
  for (_, t) in sd.fields do
    if let some v := cycleThrough prog sd.name t then throw ⟨v, .recursiveStruct v⟩
  if let some v := optionalCycle prog sd then throw ⟨v, .recursiveStruct v⟩
  atStruct (checkFieldMoves prog sd)
  atStruct (checkFieldInits prog sd)
  atStruct (checkComparable prog sd)
  pure missing

/-- The bodies of the program `prog` in the order of its declarations in
the source, the free functions and the members of the structs
interleaved, as the compiler's pass manager visits them, each with where
it is and its check in the phase `ph`, up to a stage. -/
def declBodies (prog : Program) (strict : Bool) (ph : Phase)
    (resolved : List Name := resolvedInOrder prog) :
    List (Name × (Stage → Except CheckError BodyResult)) :=
  prog.declOrder.flatMap fun
    | .func i =>
      (prog.funs[i]?.map fun fd => (fd.name, fun st => checkFun prog strict ph st fd resolved)).toList
    | .struct i ms => match prog.structs[i]? with
      | some sd => ms.filterMap fun m => (memberCheck prog strict sd resolved m).map fun (w, c) => (w, c ph)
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
error comes first. Between the two comes a value that must be destroyed by a
call and is not, which `abandoned` gives for the body (`abandonedValue`,
#2051). A missing `main` comes after every error of the flow
phase. -/
def checkFlow (prog : Program) (strict : Bool) (missing : List Rejection)
    (abandoned : Name → Option Name := fun _ => none) : Except Rejection Unit := do
  let bodies := declBodies prog strict .flow
  for (w, _) in bodies do
    if let some r := missing.find? (·.decl == w) then throw r
  for (w, check) in bodies do
    let checked := check .ends
    if let .error e := checked then
      if e matches .partiallyDestroyed _ then
        let _ ← (check .uses).mapError (⟨w, ·⟩)
      else throw ⟨w, e⟩
    if let some x := abandoned w then throw ⟨w, .missingExplicitDestruction x⟩
    let _ ← checked.mapError (⟨w, ·⟩)
  if (findFun prog "main").isNone then throw ⟨"", .noMain⟩

end MojoGrimoire.Check
