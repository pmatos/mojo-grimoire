import MojoGrimoire.Check.Program

/-!
The type phase: the compiler's first pass over the whole program, in its
order (#96 part 6). It checks the declarations in the order of the source,
resolves each free function's signature, the structs that a list or an
array of it in that signature reaches included, and checks each struct's
own declaration, and then each struct's members. A free function's
signature resolves nothing of the struct's own declaration, and a `mut`,
`var` or `ref` parameter resolves a struct only through a list or an array
of lists or arrays. A free function's signature checks the conformances of
every struct it names, though, whatever the convention (#435). A second
free `main` is checked where the first stands, once the first one's body
is checked (#852).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The free function that the declaration `d` declares, if it is one. -/
def declFun (prog : Program) : Decl → Option FunDecl
  | .func i => prog.funs[i]?
  | .struct .. => none

/-- The second free function named `main` in the order of the
declarations, if the program declares one. -/
def secondMain (prog : Program) : Option FunDecl :=
  ((prog.declOrder.filterMap (declFun prog)).filter (·.name == "main"))[1]?

/-- What Mojo reports for a second free `main`, which it checks where the
first `main` stands, once the first one's signature, shape and body are
checked, before any later declaration: its signature resolved from
`started` (`resolveSignature`), then, when it takes nothing but `out`
parameters, as the first `main()` does, a redefinition, `duplicate`, and
otherwise its shape, `noMain`, as for a first `main` of that shape. A
later `main` is checked so wherever it stands, and so is its redefinition
(#852). -/
def laterMain (prog : Program) (started : List Name) : Except Rejection Unit :=
  match secondMain prog with
  | none => pure ()
  | some fd => do
    let _ ← resolveSignature prog started fd
    if fd.params.all (·.conv == .out) then throw ⟨"", .duplicate fd.name⟩
    throw ⟨"main", .noMain⟩

/-- Checks a program in the type phase, in the compiler's order (#96 part
6): it is accepted, with the missing returns of its bodies, which the flow
phase reports, or rejected with the first error found and where it was
found. First, no struct has the name of another struct or of a function.
Then, in the order of the declarations, each free function, its name, then
at most one `out` parameter, and then its signature resolved at the
function's place, each parameter's convention with its type
(`resolveSignature`), with `main`'s signature resolved and then of
the shape that takes nothing and returns nothing, before its body, and
after it a second `main` (`laterMain`), and a function of the name of an
earlier one, and each struct's
own declaration: resolved, unless a struct before it resolved it already
(`resolveStruct`). Last, each struct in the order of the declarations
(`checkStruct`), which rejects a method that redefines an earlier one of
its name with the struct's members. Every body is checked from the structs
that the declarations resolve in their order (`resolved`), found once for
them all (#880). -/
def checkTypes (prog : Program) (strict : Bool) (resolved : List Name := resolvedInOrder prog) :
    Except Rejection (List Rejection) := do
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
      (checkFunctionName fd).mapError (⟨fd.name, ·⟩)
      (checkOuts fd.name fd.params).mapError (⟨fd.name, ·⟩)
      started ← resolveSignature prog started fd
      if fd.name == "main" then
        (checkSignature prog fd).mapError (⟨"main", ·⟩)
        unless fd.params.isEmpty && fd.result == .noneType do throw ⟨"main", .noMain⟩
      missing := missing ++ (← located fd.name (checkFun prog strict .type .ends fd resolved))
      if fd.name == "main" then laterMain prog started
    | .struct i ms =>
      let some sd := prog.structs[i]? | continue
      started ← resolveStruct prog (prog.structs.length + 1) [] started sd.name
      declared := (sd, ms) :: declared
  for (sd, ms) in declared.reverse do
    missing := missing ++ (← checkStruct prog strict sd ms resolved)
  pure missing

end MojoGrimoire.Check
