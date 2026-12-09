import MojoGrimoire.Check.Program

/-!
The type phase: the compiler's first pass over the whole program, in its
order (#96 part 6). It checks the declarations in the order of the source,
resolves each free function's signature, the structs that a list or an
array of it in that signature reaches included, and checks each struct's
own declaration, and then each struct's members. A free function's
signature resolves nothing of the struct's own type.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Resolves the structs whose declarations the types `ts` reach, in their
order: each type must be declarable, and when it is a list or an array of
a struct, under any number of lists and arrays, that struct's declaration
is resolved now (`resolveStruct`). The error of a type that no declaration
names is at `who`, the function whose signature holds it, before a later
type's struct. -/
def resolveTypes (prog : Program) (who : Name) (started : List Name) :
    List Ty → Except Rejection (List Name)
  | [] => pure started
  | t :: ts => do
    unless validTy prog t do throw ⟨who, typeError prog t⟩
    let started ← match containerStruct t with
      | some v => resolveStruct prog (prog.structs.length + 1) [] started v
      | none => pure started
    resolveTypes prog who started ts

/-- Resolves the structs whose declarations a free function's signature
reaches, at the function's place among the declarations: the type of each
parameter in order, then the result (`resolveTypes`). A parameter of the
struct's own type resolves nothing, nor does a type in the body (#359). -/
def resolveSignature (prog : Program) (started : List Name) (fd : FunDecl) :
    Except Rejection (List Name) := do
  let started ← resolveTypes prog fd.name started (fd.params.map (·.ty))
  unless fd.result == .noneType || validTy prog fd.result do
    throw ⟨fd.name, typeError prog fd.result⟩
  match containerStruct fd.result with
  | some v => resolveStruct prog (prog.structs.length + 1) [] started v
  | none => pure started

/-- Checks a program in the type phase, in the compiler's order (#96 part
6): it is accepted, with the missing returns of its bodies, which the flow
phase reports, or rejected with the first error found and where it was
found. First, no struct has the name of another struct or of a function.
Then, in the order of the declarations, each free function, its name and
then its conventions, and then its signature resolved, so that a struct
that a list or an array parameter or result reaches is resolved at the
function's place (`resolveSignature`), with `main`'s signature resolved and
then of the shape that takes nothing and returns nothing, before its body,
and a function of the name of an earlier one, and each struct's
own declaration: resolved, unless a struct before it resolved it already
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
      (checkFunctionName fd).mapError (⟨fd.name, ·⟩)
      (checkConventions fd.name fd.params).mapError (⟨fd.name, ·⟩)
      started ← resolveSignature prog started fd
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

end MojoGrimoire.Check
