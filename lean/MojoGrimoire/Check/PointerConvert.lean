import MojoGrimoire.Core.Types

/-!
Pointer types (#1822): the origins that a type names, and which pointers
convert to which.

A pointer is copied as a small value, and the type says what it may point to
and whether it may change that. A pointer converts without a call to a
pointer to the same type of value in two cases. Either both may change their
targets, or neither may, and every place of the first origin is in the
second. Or the second only reads, and both name the same places. So one
conversion widens the origin or gives up changing, but not both.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a pointer type says: the type of its target, whether it may change
it, and its origin. -/
def pointerTy? : Ty → Option (Ty × PointerKind × PointerOrigin)
  | .listIter t (.pointer k o) => some (t, k, o)
  | _ => none

/-- Whether a value of type `t` is a pointer. -/
def isPointer (t : Ty) : Bool := (pointerTy? t).isSome

/-- Whether a value of type `t` holds a pointer, itself or in its elements. -/
def holdsPointer : Ty → Bool
  | .listIter _ (.pointer ..) => true
  | .list t | .array t _ | .listIter t _ => holdsPointer t
  | _ => false

/-- The places that the pointers in a value of type `t` may point to. -/
def originParts : Ty → List OriginPart
  | .listIter t (.pointer _ o) => o.places ++ originParts t
  | .list t | .array t _ | .listIter t _ => originParts t
  | _ => []

/-- The places that the pointers in a value of type `t` may point to, each with
what its pointer may do. -/
def pointedParts : Ty → List (PointerKind × OriginPart)
  | .listIter t (.pointer k o) => o.places.map (k, ·) ++ pointedParts t
  | .list t | .array t _ | .listIter t _ => pointedParts t
  | _ => []

/-- The pointer type `t` with what a program leaves out in it taken from the
type `u` of the pointer that it is made of. -/
def fillPointer (t u : Ty) : Ty :=
  match pointerTy? t, pointerTy? u with
  | some (a, k, .open), some (b, l, o) =>
    .listIter (if a == .unknown then b else a) (.pointer (if k == .inferred then l else k) o)
  | some (.unknown, k, o), some (b, l, _) => .listIter b (.pointer (if k == .inferred then l else k) o)
  | _, _ => t

/-- The type `t` with what each pointer in it says replaced as `f` gives. -/
def mapOrigins (f : PointerKind → PointerOrigin → PointerKind × PointerOrigin) : Ty → Ty
  | .listIter t (.pointer k o) => let (k, o) := f k o; .listIter (mapOrigins f t) (.pointer k o)
  | .list t => .list (mapOrigins f t)
  | .array t n => .array (mapOrigins f t) n
  | .listIter t k => .listIter (mapOrigins f t) k
  | t => t

/-- Whether the pointer type `t`, as a program writes it, leaves its origin to
the value. -/
def leavesOrigin (t : Ty) : Bool := t matches .listIter _ (.pointer _ .open)

/-- Whether every place of the origin `a` is in the origin `b`. An
untracked origin names none. -/
def originWithin : PointerOrigin → PointerOrigin → Bool
  | _, .any => true
  | .any, _ => false
  | .untracked, _ => true
  | .static, b => b == .static
  | .parts ps, .parts qs => ps.all fun p => qs.any p.within
  | a, b => a == b

/-- Whether a pointer of type `u` may be made one of the pointer type `t` by
writing `t` before it: a conversion that may widen the origin and give up
changing at once. -/
def pointerGiven (t u : Ty) : Bool :=
  match pointerTy? t, pointerTy? u with
  | some (a, k, o), some (b, l, q) => (a == b || b == .unknown) && originWithin q o && k.join l == k
  | _, _ => false

/-- Whether a pointer that `k` and `a` describe converts to one that `l` and
`b` describe, the same type of value in both. -/
def originConverts (k : PointerKind) (a : PointerOrigin) (l : PointerKind) (b : PointerOrigin) : Bool :=
  k == l && originWithin a b || l == .reading && a == b

/-- Whether a pointer of type `actual` converts to the pointer type
`expected`. -/
def pointerConverts (actual expected : Ty) : Bool :=
  match pointerTy? actual, pointerTy? expected with
  | some (t, k, a), some (u, l, b) => t == u && originConverts k a l b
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
    else if t == u && originConverts k a l b then some 2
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
  | _, _ => true

/-- The pointer type that values of the pointer types `t` and `u` both
have. -/
def joinPointers (t u : Ty) : Option Ty :=
  match pointerTy? t, pointerTy? u with
  | some (t, k, a), some (u, l, b) =>
    if t == u then some (.listIter t (.pointer (k.join l) (a.join b))) else none
  | _, _ => none

end MojoGrimoire.Check
