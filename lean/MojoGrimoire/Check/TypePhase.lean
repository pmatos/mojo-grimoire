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
every struct it names, though, whatever the convention (#435).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The struct whose declaration the parameter `q` resolves at its
function's place: a list or an array of a struct, under any number of lists
and arrays, resolves that struct (`containerStruct`). A `mut`, `var` or
`ref` parameter resolves it only through a list or an array of lists or
arrays (`nestedContainer`): `mut x: List[Pair]` resolves nothing, and
`mut x: List[List[Pair]]` resolves `Pair`, as Mojo does (#359). -/
def paramStruct (q : Param) : Option Name :=
  match q.conv with
  | .mutable | .owned | .ref => if nestedContainer q.ty then containerStruct q.ty else none
  | _ => containerStruct q.ty

/-- Resolves the declaration of the struct that a signature reaches, if
any, now (`resolveStruct`), as a struct that starts its own resolution. -/
def resolveReached (prog : Program) (started : List Name) :
    Option Name → Except Rejection (List Name)
  | some v => resolveStruct prog (prog.structs.length + 1) [] started v
  | none => pure started

/-- Checks the conformances (`checkConformances`) of the structs `ss`, in
order: Mojo checks a struct's conformances wherever a free function's
signature names it, itself or as its elements, under any convention, before
the rest of that parameter, while its fields wait for the struct's
declaration (#435). A method's signature does not; an initializer's does,
which the model does not yet do (#873). -/
def resolveConformances (prog : Program) : List Name → Except Rejection Unit
  | [] => pure ()
  | s :: ss => do
    if let some sd := findStruct prog s then (checkConformances sd).mapError (⟨s, ·⟩)
    resolveConformances prog ss

/-- Resolves the structs whose declarations the parameters `qs` reach, one
parameter after the other, as Mojo does: each parameter's type must be
declarable, then the structs that it names have their conformances checked
(`resolveConformances`), then its convention is not `deinit`, which only a method's
`self` may have, then the struct that it reaches (`paramStruct`) is
resolved now (`resolveReached`), and then its name is not one of the names
`seen` before it. So `def g(deinit x: Nope)` is an unknown type,
`def g(x: Int, x: Int, y: Nope)` a duplicate, and both
`def g(x: List[Pair], deinit y: Int)` and `def g(x: Int, x: List[Pair])`
are `Pair`'s error. The errors of the signature itself are at `who`. -/
def resolveParams (prog : Program) (who : Name) (seen started : List Name) :
    List Param → Except Rejection (List Name)
  | [] => pure started
  | q :: qs => do
    unless validTy prog q.ty do throw ⟨who, typeError prog q.ty⟩
    resolveConformances prog (tyStructs q.ty)
    if q.conv == .deinit then throw ⟨who, .invalidConvention who⟩
    let started ← resolveReached prog started (paramStruct q)
    if seen.contains q.name then throw ⟨who, .duplicate q.name⟩
    resolveParams prog who (q.name :: seen) started qs

/-- Resolves the structs whose declarations a free function's signature
reaches, at the function's place among the declarations: each parameter in
order (`resolveParams`), then the result, whose structs have their
conformances checked (`resolveConformances`) and which resolves the struct
that a list or an array of it reaches at any depth (`containerStruct`). A
parameter or a result of the struct's own type resolves nothing of its
declaration, nor does a type in the body (#359). -/
def resolveSignature (prog : Program) (started : List Name) (fd : FunDecl) :
    Except Rejection (List Name) := do
  let started ← resolveParams prog fd.name [] started fd.params
  unless fd.result == .noneType || validTy prog fd.result do
    throw ⟨fd.name, typeError prog fd.result⟩
  resolveConformances prog (tyStructs fd.result)
  resolveReached prog started (containerStruct fd.result)

/-- Checks a program in the type phase, in the compiler's order (#96 part
6): it is accepted, with the missing returns of its bodies, which the flow
phase reports, or rejected with the first error found and where it was
found. First, no struct has the name of another struct or of a function.
Then, in the order of the declarations, each free function, its name, then
at most one `out` parameter, and then its signature resolved at the
function's place, each parameter's convention with its type
(`resolveSignature`), with `main`'s signature resolved and then of
the shape that takes nothing and returns nothing, before its body, and a
function of the name of an earlier one, and each struct's
own declaration: resolved, unless a struct before it resolved it already
(`resolveStruct`). Last, each struct in the order of the declarations
(`checkStruct`), which rejects a method that redefines an earlier one of
its name with the struct's members. -/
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
      (checkOuts fd.name fd.params).mapError (⟨fd.name, ·⟩)
      started ← resolveSignature prog started fd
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

end MojoGrimoire.Check
