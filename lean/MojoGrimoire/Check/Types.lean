import MojoGrimoire.Check.Program

/-!
The type and flow phases over a whole program: the order in which the
program's declarations and struct members are checked, and the missing
return and `main` the flow phase reports.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Checks a program in the type phase, in the compiler's order (#96 part
6): it is accepted, with the missing returns of its bodies, which the flow
phase reports, or rejected with the first error found and where it was
found. First, no struct has the name of another struct or of a function.
Then, in the order of the declarations, each free function, with `main`'s
signature, resolved and then of the shape that takes nothing and returns
nothing, before its conventions and its body,
and a function of the name of an earlier one, and each struct's own
declaration: resolved, unless a struct before it resolved it already
(`resolveStruct`). Last, each struct in the order of the declarations
(`checkStruct`), which rejects a method that redefines an earlier one of its name with the struct's members. -/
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
