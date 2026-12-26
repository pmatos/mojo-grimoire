import MojoGrimoire.Parse.VariadicValues

/-!
Functions with an origin in brackets, as values (#934).

`def f[o: ImmOrigin](ref[o] s: S) -> Int` says whether its argument may be changed, so its name is a value,
which `def f(ref s: S) -> Int` has none of. The type of this value is
`def[o: ImmOrigin](ref[o] s: S) thin -> Int`. No program can write this type, and it converts to no other but for the
names of the parameters. So it is a struct like those of functions with `*xs` (`calledStruct`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of the function `fd` with an origin in brackets as a value, with its result as a reference if it is one. -/
def originTy (prog : Program) (fd : FunDecl) : Ty :=
  match funTy prog fd, fd.origin with
  | .fn ps r effect, some os => .fn ps (referenceResult os r) effect
  | t, _ => t

/-- The origins in brackets of the parameters of the function `fd`, each by its number among those of `fd`. -/
def originNumbers (prog : Program) (fd : FunDecl) : List (List Nat) :=
  let refs := ((prog.markers.lookup fd.name).getD {}).refs
  let given := fd.params.map fun p => ((refs.lookup p.name).getD []).map (·.root)
  given.map (·.filterMap (given.flatten.eraseDups.idxOf? ·))

/-- The name of the struct that stands for the type `t` of a function whose parameters have the origins `os`
(`originNumbers`). -/
def originTyName (t : Ty) (os : List (List Nat)) : Name :=
  let text := match t with
    | .fn ps r effect => functionTrait (packType false ps r effect)
    | _ => ""
  originMark ++ "_".intercalate (os.map fun xs => String.join (xs.map toString)) ++ "__" ++ namePart text

/-- The functions of the program with an origin in brackets that some expression names as a value
(`fixedOrigins`), each with its type. -/
def originValues (prog : Program) : List (FunDecl × Ty × List (List Nat)) :=
  -- The origin of the result may be one in brackets.
  let closed (fd : FunDecl) := { fd with origin := fd.origin.map (·.filter (!isOpenRoot ·.root)) }
  let fs := prog.funs.filter fun fd => fixedOrigins prog fd && isNamedValue prog (closed fd) true
  if fs.isEmpty then [] else
    let bodies := (programBodies prog).map (·.body) ++ prog.structs.filterMap (·.deinit)
    (fs.filter fun fd => bodies.any (namedIn fd.name)).map fun fd => (fd, originTy prog fd, originNumbers prog fd)

/-- The origins of the parameters of the functions among `fs` that have the type `t` and the origins `os`. -/
def originsOf (prog : Program) (fs : List (FunDecl × Ty × List (List Nat))) (t : Ty) (os : List (List Nat)) :
    List (Name × List OriginPart) :=
  match fs.find? fun f => f.2.1 == t && f.2.2 == os with
  | some (fd, _) => ((prog.markers.lookup fd.name).getD {}).refs
  | none => []

/-- The program `prog` with a struct for the type of each function with an origin in brackets that is used as a
value, and a function that gives this value (`valueMaker`). -/
def withOriginValues (prog : Program) : Program :=
  let fs : List (FunDecl × Ty × List (List Nat)) := originValues prog
  if fs.isEmpty then prog else
  let types : List (Ty × List (List Nat)) := (fs.map (·.2)).eraseDups
  -- The numbers of these functions are negative, so that no other function has one of them.
  let numbered := fs.zipIdx.map fun ((fd, t), i) => (fd, t, -(Int.ofNat i) - 1)
  let decls := types.map fun (t, os) =>
    let own := numbered.filterMap fun ((fd, (u, ps), i) : FunDecl × (Ty × List (List Nat)) × Int) =>
      if ps == os && typeConverts u t then some (i, fd) else none
    let others := types.filterMap fun (u, ps) =>
      if u == t || ps != os then none else (conversion? u t).map fun c => (originTyName u ps, c)
    let (sd, m, ds) := calledStruct (originTyName t os) t own others
    (sd, { m with refs := originsOf prog fs t os }, ds)
  let makers := numbered.map fun (fd, (t, os), i) =>
    ({ name := valueMaker fd.name, params := [], result := .struct (originTyName t os)
       body := [.ret (some (.call (originTyName t os) [.int i]))] } : FunDecl)
  let key (sd : StructDecl) := sd.name ++ ".__call__"
  -- Compile-time code may have declared some of the structs already (`originStruct?`).
  let declared (sd : StructDecl) := prog.structs.any (·.name == sd.name)
  let structs := prog.structs.map fun sd => ((decls.find? (·.1.name == sd.name)).map (·.1)).getD sd
  let added := decls.filter (!declared ·.1)
  Program.adding { prog with
    structs := structs ++ added.map (·.1)
    markers := prog.markers ++ decls.map fun (sd, m, _) => (key sd, m)
    defaults := prog.defaults ++ decls.filterMap fun (sd, _, ds) => if ds.isEmpty then none else some (key sd, ds)
    order := if prog.order.isEmpty then [] else
      prog.order ++ added.mapIdx fun i (sd, _) => .struct (prog.structs.length + i) sd.defaultMembers } [] makers

/-- The struct that stands for the type of the function `fd` of the program `prog`, with no function yet as its
value, when `fd` has an origin in brackets: compile-time code needs the type before it has the whole program. -/
def originStruct? (prog : Program) (fd : FunDecl) : Option StructDecl :=
  if !fixedOrigins prog fd then none else
    let t := originTy prog fd
    some (calledStruct (originTyName t (originNumbers prog fd)) t [] []).1

/-- The program `prog` with a struct for each type of functions that needs one: `withCalledValues` and
`withOriginValues`. -/
def withFunctionStructs (prog : Program) : Program := withOriginValues (withCalledValues prog)

end MojoGrimoire.Parse
