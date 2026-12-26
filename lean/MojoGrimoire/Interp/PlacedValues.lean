import MojoGrimoire.Interp.AddressBook
import MojoGrimoire.Interp.Machine

/-!
Values that a program puts into raw memory (#1822).

Memory that the system gave, and the bytes of a list or an array, can hold a value that is not
made of numbers alone, such as a struct with a list. No bytes can stand for such a value, so it gets a
location and an entry of its own in the address book, in the middle of the memory
that it lies in. That memory goes on after it, and no longer has the bytes in between.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The gaps `gaps` of an entry with the one from `low` on and before `high`, in one piece with
the last one when it starts where that ends. -/
def withGap (gaps : List (Nat × Nat)) (low high : Nat) : List (Nat × Nat) :=
  match gaps with
  | (a, b) :: rest => if b == low then (a, high) :: rest else (low, high) :: gaps
  | [] => [(low, high)]

/-- The book with an entry for a value of the type `ty` at `home`, which lies from
`start` on for `size` bytes in the memory of the entry `i`, and the number of the new entry. The
addresses after it lead to the entry `i` again. -/
def AddressBook.placed (book : AddressBook) (i : Nat) (start : Nat) (ty : Ty) (size : Nat) (home : Ref) :
    AddressBook × Nat :=
  let k := book.entries.size
  let stop := start + size
  let e := book.entries[i]?
  let at_ := (book.bisect start 0 book.order.size).getD 0
  let order := if (book.order[at_]?).any (·.1 == start) then book.order.set! at_ (start, k)
    else book.order.insertIdx! (at_ + 1) (start, k)
  let next := if (order[at_]?).any (·.1 == start) then at_ + 1 else at_ + 2
  let goesOn := e.any (fun e => stop < e.start + e.size) && !(order[next]?).any (·.1 == stop)
  ({ book with
     entries := (book.entries.modify i fun e => { e with gaps := withGap e.gaps start stop }).push
       { start, size, ty, home, buffer := false, inside := some i }
     order := if goesOn then order.insertIdx! next (stop, i) else order
     places := book.places.insert home.loc k }, k)

/-- Whether a value of another entry lies in the memory of the entry `i` somewhere from
`low` on and before `high`. -/
def AddressBook.holdsPlaced (book : AddressBook) (i low high : Nat) : Bool :=
  (book.within low high).any fun (_, e) => e.inside == some i

/-- The pieces of the numbers in the memory of the entry `e` from `low` on and before `high`. -/
def AddressBook.bytesUnder (book : AddressBook) (e : AddressEntry) (low high : Nat) : Option (List WindowPiece) :=
  book.numbersIn low low high 64 [] e.ty e.start

/-- The value `v` of the memory of the entry `e` without its bytes from `low` on and before
`high`. -/
def AddressBook.withoutBytes (book : AddressBook) (e : AddressEntry) (v : Value) (low high : Nat) : Option Value := do
  (← book.bytesUnder e low high).foldlM (init := v) fun v p => do
    let bytes ← (← v.get p.steps).heldBytes? p.ty
    v.set p.steps (← Value.ofBytes p.ty (bytes.zipIdx.map fun (b, k) =>
      if p.skip ≤ k && k < p.skip + p.count then none else b))

/-- Whether the value `v` of the memory of the entry `e` still has none of its bytes from
`low` on and before `high`. -/
def AddressBook.lacksBytes (book : AddressBook) (e : AddressEntry) (v : Value) (low high : Nat) : Bool :=
  (book.bytesUnder e low high).any fun ps => ps.all fun p =>
    ((v.get p.steps).bind (·.heldBytes? p.ty)).any fun bytes =>
      ((bytes.drop p.skip).take p.count).all Option.isNone

end MojoGrimoire.Interp
