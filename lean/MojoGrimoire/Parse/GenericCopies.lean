import MojoGrimoire.Check.Generics

/-!
The variables that an instance of a generic function copies and never moves
(#2057).

Generic code is settled once, before its types are known, and copies a value of a
type parameter at its last use, where the same code for a known type moves
it (`tests/sweep/generic-structs/README.md`, point 8). The declaration of a generic
function, once inferred, has the archetypes of its type parameters in the types of
its variables, so it tells which ones these are for all of its instances.

A `ref` bound to a new value is a variable that holds it, and is copied at its last use
in the same way: a reference gives nothing away.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The variables that the statement declares, in a block of its own too, with
their types. -/
def Stmt.declared : Stmt → List (Name × Ty)
  | .decl x t _ => [(x, t)]
  | .ifElse _ a b => Stmt.blockDeclared a ++ Stmt.blockDeclared b
  | .whileLoop _ b => Stmt.blockDeclared b
  | _ => []

/-- The variables that the statements declare (`Stmt.declared`). -/
def Stmt.blockDeclared : List Stmt → List (Name × Ty)
  | [] => []
  | s :: rest => Stmt.declared s ++ Stmt.blockDeclared rest
end

/-- The parameters and variables of the function `fd`, and its result, whose types
are type parameters. -/
def boundedPlaces (prog : Program) (fd : FunDecl) : List Place :=
  let bounded (t : Ty) : Bool := match t with
    | .struct a => (findStruct prog a).any (·.archetype)
    | _ => false
  let vars := fd.params.map (fun p => (p.name, p.ty)) ++ Stmt.blockDeclared fd.body ++ [(resultName, fd.result)]
  ((vars.filter (bounded ·.2)).map (.var ·.1)).eraseDups

mutual
/-- The statement of a generic function, where each `X(copy=x)` alone is a value to discard when
`X` is one of the type parameters `tps`: it makes a copy, that dies at once, where the
same call for a known type makes nothing (`MojoGrimoire.Parse.bindCalls`). -/
def Stmt.keepingCopies (tps : List Name) : Stmt → Stmt
  | .expr (.call f [e]) => if tps.contains f && (splitKeyword e).1 == some "copy" then .discard (.call f [e]) else .expr (.call f [e])
  | .ifElse c a b => .ifElse c (Stmt.blockKeepingCopies tps a) (Stmt.blockKeepingCopies tps b)
  | .whileLoop c b => .whileLoop c (Stmt.blockKeepingCopies tps b)
  | s => s

/-- The statements, each as `Stmt.keepingCopies` gives it. -/
def Stmt.blockKeepingCopies (tps : List Name) : List Stmt → List Stmt
  | [] => []
  | s :: rest => Stmt.keepingCopies tps s :: Stmt.blockKeepingCopies tps rest
end

/-- The program `prog`, inferred, with the places that each instance of a generic function
copies (`Program.copied`), as its declaration has them. -/
def withGenericCopies (prog : Program) : Program :=
  if prog.generics.isEmpty then prog else
  let of (key : Name) (fd : FunDecl) : List (Name × Place) :=
    (((decodeInstance fd.name).bind fun (g, _) => genericDecl prog g).elim [] (boundedPlaces prog)).map (key, ·)
  let copied := prog.funs.flatMap (fun fd => of fd.name fd) ++
    prog.structs.flatMap fun sd => sd.methods.flatMap fun fd => of (methodCallee sd.name fd.name) fd
  { prog with copied := prog.copied ++ copied }

mutual
/-- The names that the statement binds with `ref`, in a block of its own too. -/
def Stmt.refNames : Stmt → List Name
  | .refDecl x _ => [x]
  | .ifElse _ a b => Stmt.blockRefNames a ++ Stmt.blockRefNames b
  | .whileLoop _ b => Stmt.blockRefNames b
  | _ => []

/-- The names that the statements bind with `ref` (`Stmt.refNames`). -/
def Stmt.blockRefNames : List Stmt → List Name
  | [] => []
  | s :: rest => Stmt.refNames s ++ Stmt.blockRefNames rest
end

/-- The names that the function `fd` binds with `ref` only. -/
def FunDecl.refNames (fd : FunDecl) : List Name :=
  let refs := Stmt.blockRefNames fd.body
  if refs.isEmpty then [] else
  let vars := (Stmt.blockDeclared fd.body).map (·.1)
  refs.eraseDups.filter fun x => !x.startsWith "$" && !vars.contains x

/-- The program `prog`, which inference made of `source`, with the variables that stand for a
`ref` of the source: `ref r = make()` holds the value that the call gives, and what takes `r`
by value copies it at its last use too, as through any reference (#1594). -/
def withHeldCopies (source prog : Program) : Program :=
  let refs := fun (key : Name) (fd : FunDecl) => match FunDecl.refNames fd with
    | [] => none
    | xs => some (key, xs)
  let held := source.funs.filterMap (fun fd => refs (baseName fd.name) fd) ++
    source.structs.flatMap fun sd => (sd.methods ++ sd.init.toList).filterMap fun fd =>
      refs (methodCallee sd.name (baseName fd.name)) fd
  if held.isEmpty then prog else
  let of (declared key : Name) : List (Name × Place) :=
    ((held.filter (·.1 == declared)).flatMap (·.2)).map fun x => (baseName key, .var x)
  let written (f : Name) : Name := ((decodeInstance f).map (·.1)).getD (baseName f)
  let copied := prog.funs.flatMap (fun fd => of (written fd.name) fd.name) ++
    prog.structs.flatMap fun sd => (sd.methods ++ sd.init.toList).flatMap fun fd =>
      of (methodCallee sd.name (written fd.name)) (methodCallee sd.name fd.name)
  { prog with copied := prog.copied ++ copied.eraseDups }

end MojoGrimoire.Parse
