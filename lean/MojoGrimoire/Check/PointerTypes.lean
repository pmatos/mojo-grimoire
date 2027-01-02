import MojoGrimoire.Check.HeldTypes
import MojoGrimoire.Core.Dict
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
the origin of the place that it is, and whether it may change. -/
structure PassedOrigin where
  name : Name
  ty : Ty
  origin : PointerOrigin
  kind : PointerKind

/-- The places that the argument `a` is. -/
def PassedOrigin.places (a : PassedOrigin) : List OriginPart := a.origin.places

/-- The origin of the part to which `steps` lead of a place with the origin `o`. What memory that no
variable holds has inside it, no variable holds. -/
def _root_.MojoGrimoire.Core.PointerOrigin.below (o : PointerOrigin) (steps : List OriginStep) : PointerOrigin :=
  match o with
  | .untracked | .static | .any => o
  | o => .of (o.places.map fun r => { r with steps := r.steps ++ steps })

/-- The names of the library's pointer types, and what each says that a
pointer may do. -/
def pointerNames : List (Name × PointerKind) :=
  [("Pointer", .inferred), ("MutPointer", .changing), ("ImmPointer", .reading)]

/-- The origins that a parameter of the type `declared` leaves to its
argument, of the type `actual`: for each name that stands for one, the
argument's origin and what its pointer may do. -/
def bindOpen : Ty → Ty → List (Name × PointerOrigin × PointerKind)
  | .listIter t (.pointer _ o), .listIter u (.pointer l a) | .listIter t (.held _ o), .listIter u (.held l a) =>
    (match o with
      | .parts [⟨x, []⟩] => if isOpenRoot x then [(x, a, l)] else []
      | _ => []) ++ bindOpen t u
  | .struct s, .struct u => ((heldParts s).2.zip (heldParts u).2).flatMap fun ((_, o), (l, a)) => match o with
    | .parts [⟨x, _⟩] => if isOpenRoot x then [(x, a, l)] else []
    | _ => []
  | .list t, .list u | .list t, .array u _ | .array t _, .array u _ | .listIter t _, .listIter u _ => bindOpen t u
  | _, _ => []

/-- The origins that the type of a receiver brings into the signature of a
library method, each with what its pointer may do: those of the parameter
`params` whose type is that of its argument in `args`. They name places of the
caller, whatever the parameters are called. -/
def receiverOrigins (params : List Param) (args : List PassedOrigin) : List (PointerKind × OriginPart) :=
  match params.find? (·.name == "self"), args.find? (·.name == "self") with
  | some p, some a => if p.ty == a.ty then pointedParts p.ty else []
  | _, _ => []

/-- The root of an origin in a signature that stands for the place `x` of the caller, not for the parameter
with that name. -/
def callerRoot (x : Name) : Name := "$caller " ++ x

/-- The place that `callerRoot` gives the root `x` for. -/
def callerRoot? (x : Name) : Option Name :=
  if x.startsWith "$caller " then some (x.drop 8).toString else none

/-- The type `t` of a signature as a call that passes `args` for the
parameters `params` meets it: each origin that names a parameter is that of
its argument. One that the type of the receiver brings stays as it is
(`receiverOrigins`), as does one that the callee names (`callerRoot`), and an origin parameter of a struct that no argument gives
stays open. -/
def substOrigins (params : List Param) (args : List PassedOrigin) (t : Ty) : Ty :=
  if !holdsPointer t then t else
  let given := receiverOrigins params args
  let opened := args.flatMap fun a =>
    ((params.find? (·.name == a.name)).map fun p => bindOpen p.ty a.ty).getD []
  let part (q : OriginPart) : PointerOrigin :=
    if given.any (·.2 == q) then .parts [q] else
    if let some x := callerRoot? q.root then .parts [{ q with root := x }] else
    match opened.lookup q.root, args.find? (·.name == q.root) with
    | some (o, _), _ => o
    | none, some a => a.origin.below q.steps
    | none, none => if q.root.startsWith "$Self." then .open else .parts [q]
  mapOrigins (fun k o =>
    let k := if given.any (·.1 == k) then k else match k with
      | .same xs => (xs.map fun x => if let some y := callerRoot? x then .same [y] else match opened.lookup x, args.find? (·.name == x) with
        | some (_, l), _ => l
        | none, some a => a.kind
        | none, none => if x.startsWith "$Self." then .inferred else .same [x]).foldl .join .changing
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
    | .element | .index | .indexBy _ => .index q (.int 0)
    | .origin | .pointee | .mut _ => q) q

/-- The place that the part `p` of an origin is. -/
def _root_.MojoGrimoire.Core.OriginPart.place (p : OriginPart) : Place := p.below (.var p.root)

/-- The place that a view of the origin part `p` is a view of: the list whose
elements it shows, or what holds them in place. -/
def _root_.MojoGrimoire.Core.OriginPart.viewed (p : OriginPart) : OriginPart :=
  if p.steps.getLast? == some .element then { p with steps := p.steps.dropLast } else p

/-- The places of the origin `o` that a pointer of type `t` names. -/
def pointedPlaces (t : Ty) (o : PointerOrigin) : List OriginPart :=
  if isHeldView t then o.places.map (·.viewed) else o.places

/-- The parts of the places `ps`, passed for the parameter `x`, that the origin
`os` of a result names. -/
def namedParts (os : List OriginPart) (x : Name) (ps : List Place) : List Place :=
  let parts := (os.filter (·.root == x)).eraseDups
  ps.flatMap fun p => parts.map (·.below p)

/-- The origins written before the parameters of the function that the program
keeps under `key`, `S.m` for a method. -/
def refOrigins (prog : Program) (key : Name) : List (Name × List OriginPart) :=
  ((prog.markers.lookup key).map (·.refs)).getD []

/-- Whether `t` names a struct with origin parameters and nothing for them, `V`. As an argument in the brackets of
another type it names no type that a value has (#2509). -/
def omitsOrigin (prog : Program) : Ty → Bool
  | .struct s => (heldParts s).2.isEmpty && !(refOrigins prog s).isEmpty
  | _ => false

/-- The name that the program keeps the method `m` of a value of the type `t`
under. -/
def methodKey (t : Ty) (m : Name) : Name :=
  match t with
  | .struct s => heldStruct s ++ "." ++ m
  | _ => m

/-- The type of `self` in the struct `s`: the struct with its own origin
parameters, `V[Self.o]`, or its name alone when it has none. -/
def ownType (prog : Program) (s : Name) : Ty :=
  .struct (heldName s ((refOrigins prog s).flatMap fun (_, os) => os.map fun o =>
    (match o.canChange? with
      | some true => .changing
      | some false => .reading
      | none => .same [o.root], .parts [o.bare])))

/-- The destructor of the struct `s` with the body `body`, whose `self` has the
struct's own type (`ownType`). -/
def ownDeinit (prog : Program) (s : Name) (body : List Stmt) : FunDecl :=
  let fd := deinitDecl s body
  { fd with params := fd.params.map fun p => { p with ty := ownType prog s } }

/-- Whether the type named `t` gives no origin that only reads for a parameter
`[o: MutOrigin]` of its struct. -/
def reachesHeld (prog : Program) (t : Name) : Bool :=
  match ownType prog (heldStruct t) with
  | .struct s => !(heldParts t).2.isEmpty && ((heldParts s).2.zip (heldParts t).2).all fun ((k, _), (l, _)) =>
      k != .changing || l != .reading
  | _ => false

/-- The type `t` that the struct `s` declares for a field or a method, in a value
of the type `actual`: each origin parameter of the struct is what that type
says. -/
def inHeld (prog : Program) (s : Name) (actual t : Ty) : Ty :=
  if !holdsPointer t then t else
  let opened := bindOpen (ownType prog s) actual
  mapOrigins (fun k o =>
    let k := match k with
      | .same [x] => ((opened.lookup x).map (·.2)).getD k
      | k => k
    let o := match o with
      | .parts [⟨x, _⟩] => ((opened.lookup x).map (·.1)).getD o
      | o => o
    (k, o)) t

/-- Whether the type `t` gives a parameter `[o: MutOrigin]` of a struct an origin that may only be
read, or that only some callers let the function change. The origin that one of the parameters `openFor`
leaves open, `v: V[_]`, is one that may be changed. A struct with a type parameter, such as an `Optional`, does so
when the type of what it holds does, `fuel` structs deep. In the struct itself, and in a function with a type
parameter, nothing is known of the origins in the type given for it (`isBrought`): the type that a program writes
answers for them. -/
def narrowsHeld (prog : Program) (openFor : List Name) (fuel : Nat) (t : Ty) : Bool :=
  match fuel, t with
  | fuel + 1, .struct s =>
    let gives := match ownType prog (heldStruct s) with
      | .struct own => ((heldParts own).2.zip (heldParts s).2).any fun ((k, _), (l, _)) =>
        k == .changing && match l with
          | .reading => true
          | .same [x] => !isBrought x && ((originName? x).bind fun y => (y.splitOn ".").head?).all (!openFor.contains ·)
          | .same _ => true
          | _ => false
      | _ => false
    let holds := (refOrigins prog (heldStruct s)).any fun (_, os) => os.any (isBrought ·.root)
    gives || holds && ((dataStruct prog s).elim [] (·.fields)).any fun (_, u) =>
      narrowsHeld prog openFor fuel (inHeld prog (heldStruct s) t u)
  | fuel + 1, .list u | fuel + 1, .listIter u _ | fuel + 1, .array u _ => narrowsHeld prog openFor fuel u
  | _, _ => false

/-- The error of a type that a program writes and that gives a parameter `[o: MutOrigin]` an origin which
the function may not change (`narrowsHeld`). -/
def narrowedError? (prog : Program) (openFor : List Name) (t : Ty) : Option CheckError :=
  if holdsPointer t && narrowsHeld prog openFor (2 * prog.structs.length + 8) t then some (.typeMismatch t t) else none

/-- The convention that a pointer argument counts as an access of its
target by: one that may change it does, unless the parameter's type says that
it only reads. -/
def pointerConv (declared actual : PointerKind) : Conv :=
  if declared == .reading || actual == .reading then .read else .mutable

/-- The origin of a dictionary in place of that of its hidden list of pairs. -/
def _root_.MojoGrimoire.Core.PointerOrigin.withoutEntries : PointerOrigin → PointerOrigin
  | .parts ps => .parts (ps.map fun q =>
      if q.steps.getLast? == some (.field entriesField) then { q with steps := q.steps.dropLast } else q)
  | o => o

/-- The list or array that the place `p` takes the next element of, when it is
what the name of a `for ref` stands for, and the dictionary when it stands for a pair of one, its key or its value.
The pair may be a hidden variable (`visitedPair`), which stands for the dictionary itself. -/
def loopedOver? (p : Place) : Option Place :=
  match p with
  | .index q (.call rangeNext _) | .index q (.binary .sub _ (.call rangeNext _)) => some q
  | .index (.field q _) (.call "$tableAt" [_, .call rangeNext _])
  | .field (.index (.field q _) (.call "$tableAt" [_, .call rangeNext _])) _ => some q
  | .field (.var y) _ => if y.startsWith visitedPair then some (.var y) else none
  | _ => none

end MojoGrimoire.Check
