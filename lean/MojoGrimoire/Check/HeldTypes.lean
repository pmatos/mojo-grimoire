import MojoGrimoire.Check.PointerConvert
import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Print.Type

/-!
Types that name origins inside another type (#1822).

A type of tuples or of optional values is a struct named by the text of the
types that it holds. When one of these is the type of a pointer or of a view,
the text cannot name its origin, since `(Pointer(to=a), 1)` and
`(Pointer(to=b), 1)` would be of two structs. So the struct has an origin
parameter for each origin, `Tuple[Pointer[Int, Self.held0], Int]`, and the type of
a value names the origins after it, as that of any struct with origin
parameters does (`MojoGrimoire.Core.heldName`).

What the values of such a type hold is read from its declaration: the elements of
a tuple, the value of an optional value and the values of a variant.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The origins in the type `t`, each with what its pointer may do, in the
order in which `closedTy` finds them. A view tells none, and a pointer to memory
that no variable holds says in the text of its type all that it may point to
(#2086). -/
def originsIn : Ty → List HeldOrigin
  | .listIter t (.pointer _ .untracked) | .listIter t (.pointer _ .static) => originsIn t
  | .listIter t (.pointer k o) | .listIter t (.held k o) => (k, o) :: originsIn t
  | .listIter t (.view _) => (.inferred, .open) :: originsIn t
  | .struct s => (heldParts s).2
  | .list t | .array t _ | .listIter t _ => originsIn t
  | _ => []

/-- The origin parameter `o` as the type of a pointer names it: the pointer may
do what the one that the caller has may. -/
def broughtOrigin (o : Name) : HeldOrigin := (.same [openRoot o], .parts [⟨openRoot o, []⟩])

/-- The type `t` with an origin parameter in the place of each origin, which
`name` names, from the number `k` on. -/
def closedTy (name : Nat → Name) (k : Nat) : Ty → Ty
  | .listIter t l@(.pointer _ .untracked) | .listIter t l@(.pointer _ .static) => .listIter (closedTy name k t) l
  | .listIter t (.pointer ..) =>
    let (l, o) := broughtOrigin (name k); .listIter (closedTy name (k + 1) t) (.pointer l o)
  | .listIter t (.held ..) | .listIter t (.view _) =>
    let (l, o) := broughtOrigin (name k)
    -- A view of a text only reads it.
    .listIter (closedTy name (k + 1) t) (.held (if t == .struct "$text" then .reading else l) o)
  | .struct s =>
    let (b, os) := heldParts s
    .struct (heldName b (os.zipIdx.map fun (_, i) => broughtOrigin (name (k + i))))
  | .list t => .list (closedTy name k t)
  | .array t n => .array (closedTy name k t) n
  | .listIter t l => .listIter (closedTy name k t) l
  | t => t

/-- The name of the origin parameter of number `k` of a struct of the library that
holds values whose types name origins. -/
def heldSlot (k : Nat) : Name := s!"Self.held{k}"

/-- Whether the origin `x` is one that `heldSlot` names, which only the library's
own methods have. -/
def isHeldSlot (x : Name) : Bool := x.startsWith "$Self.held" && isOpenRoot x

/-- The types `ts` of what a tuple or an optional value holds, each with the
origin parameters of the struct in the place of its origins (`heldSlot`). -/
def closedTypes (ts : List Ty) : List Ty :=
  (ts.foldl (fun (k, out) t => (k + (originsIn t).length, out ++ [closedTy heldSlot k t])) (0, ([] : List Ty))).2

/-- The text of the type `t` in the name of a function of the library that is made for it: the origins in it
are parameters of the function (`heldSlot`). -/
def closedText (t : Ty) : String := Print.tyText (if holdsPointer t then closedTy heldSlot 0 t else t)

/-- The type of the library's struct that `name` names by the texts of the
types `ts` which it holds: their origins stand after the name. -/
def holdingTy (name : List String → Name) (ts : List Ty) : Ty :=
  .struct (heldName (name ((closedTypes ts).map Print.tyText)) (ts.flatMap originsIn))

/-- The type of tuples whose elements have the types `ts`. -/
def tupleOf (ts : List Ty) : Ty := holdingTy tupleName ts

/-- The type of optional values that hold a `t`. -/
def optionalOf (t : Ty) : Ty := holdingTy (fun xs => optionalName (xs.headD "")) [t]

/-- The type `t` of a part of a struct whose type a tuple or an optional value
has, in a value of the type named `s`: its origin parameters are what that
type says. A part that only reads what it shows does so in each. -/
def openedTy (s : Name) (t : Ty) : Ty :=
  let os := (heldParts s).2
  if os.isEmpty then t else
  let slots := (List.range os.length).map (openRoot <| heldSlot ·)
  mapOrigins (fun k o => match o with
    | .parts [⟨x, _⟩] => ((slots.zip os).lookup x).elim (k, o) fun (l, o) => (if k == .reading then k else l, o)
    | o => (k, o)) t

/-- The types of the elements of the tuples of type `t`, if `t` is a type
of tuples that the program declares. -/
def tupleTypes? (prog : Program) (t : Ty) : Option (List Ty) :=
  match t with
  | .struct s => if isTupleName s then (findStruct prog s).map (·.fields.map (openedTy s ·.2)) else none
  | _ => none

/-- The type of what the optional values of type `t` hold, if `t` is a type
of them that the program declares. -/
def heldTy? (prog : Program) (t : Ty) : Option Ty :=
  match t with
  | .struct s => if isOptionalName s then
      match findStruct prog s with
      | some { fields := [(_, .list u)], .. } => some (openedTy s u)
      | _ => none
    else none
  | _ => none

/-- The types of the values that the variants of the type `t` hold, if `t` is
a type of them that the program declares (#2059). -/
def variantTypes? (prog : Program) (t : Ty) : Option (List Ty) :=
  match t with
  | .struct s => if isVariantName s then
      (findStruct prog s).map fun sd => sd.fields.filterMap fun (_, t) => match t with
        | .list u => some u
        | _ => none
    else none
  | _ => none

end MojoGrimoire.Check
