import MojoGrimoire.Check.PointerConvert
import MojoGrimoire.Core.Program

/-!
The origins in a signature, and what a caller makes of them (#1822).

The type of a parameter or of a result names origins by the parameters: the
result `Pointer[Int, origin_of(a)]` points to what the caller passes for `a`,
and `p.origin` is the origin of the pointer passed for `p`. A parameter
`p: Pointer[Int, _]`, and one whose origin is a parameter `[o: Origin]` of the
function, takes a pointer of any origin. Each call puts its arguments' places
and origins in the place of these.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a call passes for the parameter `name`: the type of the argument,
the places that it is, and whether it may change. -/
structure PassedOrigin where
  name : Name
  ty : Ty
  places : List OriginPart
  kind : PointerKind

/-- The names of the library's pointer types, and what each says that a
pointer may do. -/
def pointerNames : List (Name × PointerKind) :=
  [("Pointer", .inferred), ("MutPointer", .changing), ("ImmPointer", .reading)]

/-- The origins that a parameter of the type `declared` leaves to its
argument, of the type `actual`: for each name that stands for one, the
argument's origin and what its pointer may do. -/
def bindOpen : Ty → Ty → List (Name × PointerOrigin × PointerKind)
  | .listIter t (.pointer _ o), .listIter u (.pointer l a) =>
    (match o with
      | .parts [⟨x, []⟩] => if isOpenRoot x then [(x, a, l)] else []
      | _ => []) ++ bindOpen t u
  | .list t, .list u | .array t _, .array u _ | .listIter t _, .listIter u _ => bindOpen t u
  | _, _ => []

/-- The type `t` of a signature as a call that passes `args` for the
parameters `params` meets it: each origin that names a parameter is that of
its argument. -/
def substOrigins (params : List Param) (args : List PassedOrigin) (t : Ty) : Ty :=
  if !holdsPointer t then t else
  let opened := args.flatMap fun a =>
    ((params.find? (·.name == a.name)).map fun p => bindOpen p.ty a.ty).getD []
  let part (q : OriginPart) : PointerOrigin :=
    match opened.lookup q.root, args.find? (·.name == q.root) with
    | some (o, _), _ => o
    | none, some a => .of (a.places.map fun r => { r with steps := r.steps ++ q.steps })
    | none, none => .parts [q]
  mapOrigins (fun k o =>
    let k := match k with
      | .same xs => (xs.map fun x => match opened.lookup x, args.find? (·.name == x) with
        | some (_, l), _ => l
        | none, some a => a.kind
        | none, none => .same [x]).foldl .join .changing
      | k => k
    let o := match o with
      | .parts (q :: qs) => qs.foldl (fun o q => o.join (part q)) (part q)
      | o => o
    (k, o)) t

/-- The place that the part `p` of an origin is, when its variable is the place
`q`. For an element it is the first, which stands for each. -/
def _root_.MojoGrimoire.Core.OriginPart.below (p : OriginPart) (q : Place) : Place :=
  p.steps.foldl (fun q s => match s with
    | .field f => .field q f
    | .element | .index => .index q (.int 0)
    | .origin | .pointee | .mut _ => q) q

/-- The place that the part `p` of an origin is. -/
def _root_.MojoGrimoire.Core.OriginPart.place (p : OriginPart) : Place := p.below (.var p.root)

/-- The parts of the places `ps`, passed for the parameter `x`, that the origin
`os` of a result names. -/
def namedParts (os : List OriginPart) (x : Name) (ps : List Place) : List Place :=
  let parts := (os.filter (·.root == x)).eraseDups
  ps.flatMap fun p => parts.map (·.below p)

/-- The origins written before the parameters of the function that the program
keeps under `key`, `S.m` for a method. -/
def refOrigins (prog : Program) (key : Name) : List (Name × List OriginPart) :=
  ((prog.markers.lookup key).map (·.refs)).getD []

/-- The name that the program keeps the method `m` of a value of the type `t`
under. -/
def methodKey (t : Ty) (m : Name) : Name :=
  match t with
  | .struct s => s ++ "." ++ m
  | _ => m

/-- The convention that a pointer argument counts as an access of its
target by: one that may change it does, unless the parameter's type says that
it only reads. -/
def pointerConv (declared actual : PointerKind) : Conv :=
  if declared == .reading || actual == .reading then .read else .mutable

end MojoGrimoire.Check
