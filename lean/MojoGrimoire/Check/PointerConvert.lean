import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Held
import MojoGrimoire.Core.TextView

/-!
Pointer types (#1822): the origins that a type names, and which pointers
convert to which.

A pointer is copied as a small value, and the type says what it may point to
and whether it may change that. A pointer converts without a call to a
pointer to the same type of value in two cases. Either both may change their
targets, or neither may, and every place of the first origin is in the
second. Or the second only reads, and both name the same places. So one
conversion widens the origin or gives up changing, but not both.

A view whose type names its origin, `Span[T, Self.o]`, follows the same rules:
it counts as a pointer to a view of that origin (`isHeldView`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a pointer type says: the type of its target, whether it may change
it, and its origin. The target of a view that names its origin is the view. -/
def pointerTy? : Ty → Option (Ty × PointerKind × PointerOrigin)
  | .listIter t (.pointer k o) => some (t, k, o)
  | .listIter t (.held k o) => some (heldViewTy t, k, o)
  | _ => none

/-- Whether `t` is the type of a view that names its origin. -/
def isHeldView (t : Ty) : Bool := t matches .listIter _ (.held ..)

/-- Whether a value of type `t` is a pointer, or a view that names its origin. -/
def isPointer (t : Ty) : Bool := (pointerTy? t).isSome

/-- Whether a value of type `t` is a pointer that a program can index, compare
and move, not a view. -/
def namesPlaces (t : Ty) : Bool := isPointer t && !isHeldView t

/-- The type of a pointer to a value of type `t`, or of the view `t` that names
its origin. -/
def pointerOf (t : Ty) (k : PointerKind) (o : PointerOrigin) : Ty :=
  match t with
  | .listIter u (.view _) => .listIter u (.held k o)
  | t => .listIter t (.pointer k o)

/-- Whether a value of type `t` holds a pointer, itself or in its elements. -/
def holdsPointer : Ty → Bool
  | .listIter _ (.pointer ..) | .listIter _ (.held ..) => true
  | .struct s => !(heldParts s).2.isEmpty
  | .list t | .array t _ | .listIter t _ => holdsPointer t
  | _ => false

/-- Whether a value of type `t` is a pointer, or holds nothing but pointers in
its elements, so that no program sees its end. A struct that holds a pointer
may have a destructor, and fields of other types. -/
def onlyPointers : Ty → Bool
  | .listIter _ (.pointer ..) | .listIter _ (.held ..) => true
  | .list t | .array t _ | .listIter t _ => onlyPointers t
  | _ => false

/-- The places that the pointers in a value of type `t` may point to. -/
def originParts : Ty → List OriginPart
  | .listIter t (.pointer _ o) | .listIter t (.held _ o) => o.places ++ originParts t
  | .struct s => (heldParts s).2.flatMap (·.2.places)
  | .list t | .array t _ | .listIter t _ => originParts t
  | _ => []

/-- The places that the pointers in a value of type `t` may point to, each with
what its pointer may do. -/
def pointedParts : Ty → List (PointerKind × OriginPart)
  | .listIter t (.pointer k o) | .listIter t (.held k o) => o.places.map (k, ·) ++ pointedParts t
  | .struct s => (heldParts s).2.flatMap fun (k, o) => o.places.map (k, ·)
  | .list t | .array t _ | .listIter t _ => pointedParts t
  | _ => []

/-- The pointer type `t` with what a program leaves out in it taken from the
type `u` of the pointer that it is made of. -/
def fillPointer (t u : Ty) : Ty :=
  match pointerTy? t, pointerTy? u with
  | some (a, k, .open), some (b, l, o) =>
    pointerOf (if a == .unknown then b else a) (if k == .inferred then l else k) o
  | some (.unknown, k, o), some (b, l, _) => pointerOf b (if k == .inferred then l else k) o
  | none, none => match t, u with
    | .struct s, .struct v =>
      let (b, os) := heldParts s
      let filled := (os.zip (heldParts v).2).map fun ((k, o), (l, a)) =>
        (if k == .inferred then l else k, if o == .open then a else o)
      if b == heldStruct v then .struct (heldName b filled) else t
    | _, _ => t
  | _, _ => t

/-- The type `t` with what each pointer in it says replaced as `f` gives. -/
def mapOrigins (f : PointerKind → PointerOrigin → PointerKind × PointerOrigin) : Ty → Ty
  | .listIter t (.pointer k o) => let (k, o) := f k o; .listIter (mapOrigins f t) (.pointer k o)
  | .listIter t (.held k o) => let (k, o) := f k o; .listIter (mapOrigins f t) (.held k o)
  | .struct s => let (b, os) := heldParts s; .struct (heldName b (os.map fun (k, o) => f k o))
  | .list t => .list (mapOrigins f t)
  | .array t n => .array (mapOrigins f t) n
  | .listIter t k => .listIter (mapOrigins f t) k
  | t => t

/-- Whether a value of the type `t` is one of the type `u`, which names origins, but for these: whether they agree is known
only once a call has given the parameters among them. A text that the program holds from its start is a view of any
origin's text here. -/
def alikeButOrigins (t u : Ty) : Bool :=
  let plain := mapOrigins fun _ _ => (.inferred, .open)
  holdsPointer u && (plain t == plain u ||
    (t matches .str _ || t == staticText) && u matches .listIter (.struct "$text") (.held ..))

/-- Whether the type `t` of an argument and `u` of a parameter are types of views of elements of one type, one of which at
least names the origin of what it shows, or types that hold such, or one struct whose origins `u` leaves open, as the type of
`self` does. Whether the origins agree is found once an overload is chosen (#1820). -/
def sameElements : Ty → Ty → Bool
  | .listIter t (.held ..), .listIter u (.held ..) | .listIter t (.held ..), .listIter u (.view _)
  | .listIter t (.view _), .listIter u (.held ..) => t == u
  | .list t, .list u => sameElements t u
  | .struct s, .struct t =>
    let (name, origins) := heldParts t
    !origins.isEmpty && (heldParts s).1 == name && origins.all fun (_, o) => o.places.any (isOpenRoot ·.root)
  | _, _ => false

/-- The type `t` of a parameter with each origin parameter in it left to the argument (`leavesOrigin`): only
the call says what these are. -/
def leftToArgument (t : Ty) : Ty :=
  if !holdsPointer t then t else
  mapOrigins (fun k o => if o.places.any (isOpenRoot ·.root) then (if k == .reading then k else .inferred, .open) else (k, o)) t

/-- The type `t` with what is left open in it as the elements of a literal say, which has the type `u` with nothing
expected of it. -/
def fromElements : Ty → Ty → Ty
  | .list t, .list u | .list t, .array u _ => .list (fromElements t u)
  | .array t n, .list u | .array t n, .array u _ => .array (fromElements t u) n
  | t, u => fillPointer t u

/-- Whether the pointer type `t`, as a program writes it, leaves its origin to
the value. -/
def leavesOrigin : Ty → Bool
  | .listIter _ (.pointer _ .open) | .listIter _ (.held _ .open) => true
  | .struct s => (heldParts s).2.any (·.2 == .open)
  | _ => false

/-- Whether `t` is the type of a list whose element type leaves its origin open. No value has such a type, not even an
empty list: `List[V[_]]` names no type of an element. -/
def openElements : Ty → Bool
  | .list t => leavesOrigin t || openElements t
  | _ => false

/-- Whether every place of the origin `a` is in the origin `b`. An
untracked origin names none. -/
def originWithin : PointerOrigin → PointerOrigin → Bool
  | _, .any => true
  | .any, _ => false
  | .untracked, _ => true
  | .static, b => b == .static
  | .parts ps, .parts qs => ps.all fun p => qs.any p.within
  | a, b => a == b

/-- Whether the type `expected` is that of a view of any origin and `actual` that of one of the places that it names: a
pointer may widen its origin so, but no view does. -/
def widensView (actual expected : Ty) : Bool :=
  match actual, expected with
  | .listIter _ (.held _ (.parts _)), .listIter _ (.held _ .any) => true
  | _, _ => false

/-- Whether a pointer of type `u` may be made one of the pointer type `t` by
writing `t` before it: a conversion that may widen the origin and give up
changing at once. -/
def pointerGiven (t u : Ty) : Bool :=
  if widensView u t then false else
  match pointerTy? t, pointerTy? u with
  | some (a, k, o), some (b, l, q) => (a == b || b == .unknown) && originWithin q o && k.join l == k
  | none, none => match t, u with
    | .struct s, .struct v => heldStruct s == heldStruct v && ((heldParts s).2.zip (heldParts v).2).all
      fun ((k, o), (l, q)) => q == .open || originWithin q o && k.join l == k
    | _, _ => false
  | _, _ => false

/-- Whether a pointer that `k` and `a` describe converts to one that `l` and
`b` describe, the same type of value in both. -/
def originConverts (k : PointerKind) (a : PointerOrigin) (l : PointerKind) (b : PointerOrigin) : Bool :=
  k == l && originWithin a b || l == .reading && a == b

/-- Whether a pointer of type `actual` converts to the pointer type
`expected`, or a struct that holds pointers to the same struct with wider
origins. An origin that `expected` leaves to the argument, as the type of a function does, is any, where
the pointer may do what `expected` says, but not in a view (#2504). -/
def pointerConverts (actual expected : Ty) : Bool :=
  match pointerTy? actual, pointerTy? expected with
  | some (t, k, a), some (u, l, b) => t == u && !widensView actual expected &&
      (originConverts k a l b || b == .open && !isHeldView expected && (l != .changing || k == .changing))
  | none, none => match actual, expected with
    | .struct s, .struct u => !(heldParts s).2.isEmpty && heldStruct s == heldStruct u &&
      ((heldParts s).2.zip (heldParts u).2).all fun ((k, a), (l, b)) => k == l && originWithin a b
    | _, _ => false
  | _, _ => false

/-- What the conversions count that a pointer of type `actual` needs, each twice (#1820), to be passed for a
parameter of the pointer type `expected`, when it can be. An origin that the
call gives, or that names another parameter, fits any origin. -/
def pointerCost (actual expected : Ty) : Option Nat :=
  match pointerTy? actual, pointerTy? expected with
  | some (t, k, a), some (u, l, b) =>
    if b matches .open | .parts _ then
      if t != u then none
      else match l with
        | .changing => if k == .changing then some 0 else none
        | .reading => some (if k == .reading then 0 else 2)
        | _ => some 0
    else if actual == expected then some 0
    else if t == u && originConverts k a l b && !widensView actual expected then some 2
    else none
  | _, _ => none

/-- What a call gives for the pointers in the types `ts` of its parameters:
each origin that they leave open, and whether a pointer may change its target
where they leave that open too. -/
def pointerBindings (ts : List Ty) : Nat :=
  let opened := (ts.flatMap pointedParts).filterMap fun (k, p) =>
    if isOpenRoot p.root then some (p.root, k matches .same _) else none
  (opened.map (·.1)).eraseDups.length + ((opened.filter (·.2)).map (·.1)).eraseDups.length

/-- Whether the error of a pointer that does not convert is a type mismatch:
the target may change what it points to, or neither origin names a place. -/
def pointerMismatch (actual expected : Ty) : Bool :=
  match pointerTy? actual, pointerTy? expected with
  | some (t, _, a), some (u, l, b) => t != u || l == .changing || (a.places ++ b.places).isEmpty
  | none, none => match actual, expected with
    -- A tuple is made of another one by converting each element.
    | .struct s, .struct v => !(isTupleName s && heldStruct s == heldStruct v && (heldParts v).2.all (·.1 == .reading))
    | _, _ => true
  | _, _ => true

/-- Whether `t` and `u` are both the types of pointers, or types of one struct, which
may differ in the origins that they name. -/
def samePointers (t u : Ty) : Bool :=
  match t, u with
  | .struct s, .struct v => heldStruct s == heldStruct v
  | _, _ => isPointer t && isPointer u

/-- The pointer type that values of the pointer types `t` and `u` both
have. -/
def joinPointers (t u : Ty) : Option Ty :=
  match pointerTy? t, pointerTy? u with
  | some (t, k, a), some (u, l, b) =>
    if t == u then some (pointerOf t (k.join l) (a.join b)) else none
  | _, _ => none

end MojoGrimoire.Check
