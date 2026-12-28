import MojoGrimoire.Check.Program

/-!
The type phase: the compiler's first pass over the whole program, in its
order (#96 part 6). It checks the declarations in the order of first
occurrence of each name. It resolves each free function's signature,
including the structs that a list or an array in that signature reaches,
and checks each struct's own declaration, then each struct's members.
A free function's signature resolves nothing of the struct's own
declaration, and a `mut`,
`var` or `ref` parameter resolves a struct only through a list or an array
of lists or arrays. A free function's signature checks the conformances of
every struct it names, though, whatever the convention (#435). A later
free function of the name of an earlier one, a second `main` included, is
checked where the first of its name stands, once the first one's body is
checked (#852).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The second free function named `name` in the order of the
declarations, if the program declares one. -/
def laterDecl (prog : Program) (name : Name) : Option FunDecl :=
  if repeats prog name then (matchingFuns prog (· == name))[1]? else none

/-- What Mojo reports for a later free function of the name `name`, which
it checks where the first of that name stands, once the first one's
signature, shape and body are checked, before any later declaration: its
signature resolved from `started` (`resolveSignature`), its decorators, then a
redefinition, `duplicate`. A second `main` that takes anything but `out`
parameters, which the first `main()` does not, has the shape no `main`
has, `noMain`, instead. Only the declarations of a name that are no
overload set the model supports keep that name (#787), so a later one is
a redefinition, or has an error of its own in its signature (#852). -/
def laterDecls (prog : Program) (started : List Name) (name : Name) : Except Rejection Unit :=
  match laterDecl prog name with
  | none => pure ()
  | some fd => do
    let _ ← resolveSignature prog started fd
    (decoratorErrors prog .function (overloadName name 1)).mapError (⟨name, ·⟩)
    if name == "main" && !fd.params.all (·.conv == .out) then throw ⟨"main", .noMain⟩
    throw ⟨"", .duplicate fd.name⟩

/-- Checks a program in the type phase, in the compiler's order (#96 part
6): it is accepted, with the missing returns of its bodies, which the flow
phase reports, or rejected with the first error found and where it was
found. First come the names that the file declares (`checkFileNames`), and the
decorators of the constants.
Then visit declarations in the order of the names first declared
(`typeOrder`). For each free function check its name, that it has at most
one `out` parameter, and its signature, each parameter's convention with
its type (`resolveSignature`). Resolve `main`'s signature before checking
that it takes nothing and returns nothing. Then check its body, and then reject
a decorator that the language does not know (`unknownDecorators`), before the
next overload or a redefinition (`laterDecls`). At a struct resolve its
own declaration unless a struct before it resolved it already
(`resolveRoot`). Last visit each struct in declaration order
(`checkStruct`), which rejects a method that redefines an earlier one of
its name with the struct's members, and last reject one of the library that
holds what it may not (`unprovenName?`), as a body names it. Every body is checked from the structs
that the declarations resolve in their order (`resolved`), found once for
them all (#880). In a program of several files the main file comes first,
whole: the members of its structs before any declaration of another file
(#1817). -/
def checkTypes (prog : Program) (strict : Bool) (resolved : Resolutions := resolvedInOrder prog) :
    Except Rejection (List Rejection) := do
  (checkFileNames prog).mapError (⟨"", ·⟩)
  (constantDecorators prog).mapError (⟨"", ·⟩)
  let mut missing : List Rejection := []
  let mut seen : List Name := []
  let mut declared : List (StructDecl × List Member) := []
  let mut started : List Name := []
  let mut inMain := true
  for d in typeOrder prog do
    let name : Option Name := match d with
      | .func i => prog.funs[i]?.map FunDecl.name
      | .struct i _ => prog.structs[i]?.map StructDecl.name
    if inMain && name.any (ofOtherFile prog.mark) then
      inMain := false
      for (sd, ms) in declared.reverse do
        missing := missing ++ (← checkStruct prog strict sd ms resolved)
      declared := []
    match d with
    | .func i =>
      let some fd := prog.funs[i]? | continue
      if seen.contains fd.name then throw ⟨"", .duplicate fd.name⟩
      seen := fd.name :: seen
      (checkFunctionName fd).mapError (⟨fd.name, ·⟩)
      (checkOuts fd.name fd.params).mapError (⟨fd.name, ·⟩)
      started ← resolveSignature prog started fd
      if fd.name == "main" then
        (checkSignature prog fd).mapError (⟨"main", ·⟩)
        unless fd.params.isEmpty && fd.result == .noneType && fd.raises.type == errorType do throw ⟨"main", .noMain⟩
      missing := missing ++ (← located fd.name (checkFun prog strict .type .ends fd resolved))
      (unknownDecorators prog .function fd.name).mapError (⟨fd.name, ·⟩)
      laterDecls prog started fd.name
    | .struct i ms =>
      let some sd := prog.structs[i]? | continue
      started ← resolveRoot prog (prog.structs.length + 1) started sd.name
      declared := (sd, ms) :: declared
  let (late, now) := declared.reverse.partition fun (sd, _) => (unprovenName? prog 8 sd.name).isSome
  for (sd, ms) in now do
    missing := missing ++ (← checkStruct prog strict sd ms resolved)
  if let (sd, _) :: _ := late then throw ⟨sd.name, typeArgumentMismatch⟩
  pure missing

end MojoGrimoire.Check
