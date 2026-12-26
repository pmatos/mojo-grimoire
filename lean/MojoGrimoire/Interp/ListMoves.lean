import MojoGrimoire.Interp.Prepare

/-!
The moves that a list makes of its elements (#1824).

A list keeps its elements side by side, so an operation on it moves them. A
list that needs more room moves every element to its new storage, first
first. An element that comes into the list is moved into its place, also
when the program transfers it. One that `pop` takes out is moved twice: out
of its place, and, once the elements behind it are each moved one place
down, out of the method. `insert` moves the elements from its index on one
place up, the last first. To exchange two elements moves the first, the
second and the first again.

An array that is made from nothing or by a function (#2060) has each element
built in its place (`$build`), which moves none.

A move of an element shows only when its type, or a part of it, declares a
move initializer. A list that is an element moves as a whole, and none of
its own elements does.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The positions of the elements that an exchange of those at `i` and `j`
moves, in order: none when they are one element. -/
def exchangeMoves (i j : Nat) : List Nat := if i == j then [] else [i, j, i]

/-- The integers among the arguments `vs`, negative ones left out. -/
def positions (vs : List Value) : List Nat :=
  vs.filterMap fun
    | .int k | .intLit k => if k < 0 then none else some k.toNat
    | _ => none

/-- Whether the method `m` is `extend` by a span: a view (#1225), or an
array, whose elements the list copies. -/
def extendsBySpan (m : Name) : Bool := m == "extend$view" || (extendSpanLength m).isSome

/-- The length that the method `m`, called with the arguments `vs` on a list
of `n` elements, needs room for, or 0 when it adds no element. -/
def roomFor (m : Name) (n : Nat) (vs : List Value) : Nat :=
  match m, vs with
  | "append", _ | "extend$int", _ | "insert", _ => n + 1
  | "resize", _ | "_unchecked_grow", _ => (positions vs).headD 0
  | _, [.list other _] => if m == "extend" || extendsBySpan m then n + other.length else 0
  | _, [.view _ _ length] => if extendsBySpan m then n + length else 0
  | _, _ => 0

/-- The positions of the elements that the method `m`, called with the
arguments `vs` on a list of `n` elements with room for `cap`, moves before
it changes the list, in order. -/
def movesBefore (m : Name) (n cap : Nat) (vs : List Value) : List Nat :=
  let all := List.range n
  let grown := if grownCapacity cap (roomFor m n vs) == cap then [] else all
  match m, positions vs with
  | "reserve", [k] => if cap < k then all else []
  | "_realloc", [k] => if cap == k then [] else all
  | "_grow_amortized", [k] => if grownCapacity cap k == cap then [] else all
  | "insert", i :: _ => grown ++ (all.drop i).reverse
  | "pop", [] => if n == 0 then [] else [n - 1, n - 1]
  | "pop", [i] => if i < n then i :: all.drop (i + 1) ++ [i] else []
  | "reverse", [] => (List.range (n / 2)).flatMap fun i => exchangeMoves i (n - 1 - i)
  | "swap_elements", [i, j] | "unsafe_swap_elements", [i, j] => if i < n && j < n then exchangeMoves i j else []
  | _, _ => grown

/-- The positions of the elements that the method `m`, called with the
arguments `vs` on a list that had `n` elements, moves into their places, in
order. -/
def movesInto (m : Name) (n : Nat) (vs : List Value) : List Nat :=
  match m, vs, positions vs with
  | "append", _, _ => [n]
  | "insert", _, i :: _ | "unsafe_set", _, i :: _ => [i]
  | "extend", [.list other _], _ => (List.range other.length).map (n + ·)
  | _, _, _ => []

/-- Moves the elements at the positions `ks` of the list at `r` with
`move`, in order. -/
def moveElements (move : Value → EvalM Value) (r : Ref) (ks : List Nat) : EvalM Unit :=
  ks.forM fun k => do
    let e := { r with path := r.path ++ [.elem k] }
    writeRef e (← move (← readRef e))

/-- Runs `call`, the method `m` with the arguments `vs` of the list at `r`, or of a view of
one, with the moves of its elements around it. A view exchanges two as a list does, and
moves no others. Without `move`, no type of the
program has a move initializer, and there is nothing to run. -/
def withMoves {α : Type} (move : Option (Value → EvalM Value)) (r : Ref) (m : Name)
    (vs : List Value) (call : EvalM α) : EvalM α := do
  let some move := move | call
  let (es, cap) ← match ← readRef r (elements := false) with
    | .list es cap => pure (es, cap)
    | .view origin first length =>
      if ["swap_elements", "unsafe_swap_elements"].contains m then moveElements move origin ((movesBefore m length length vs).map (first + ·))
      return ← call
    | _ => return ← call
  moveElements move r (movesBefore m es.length cap vs)
  let result ← call
  moveElements move r (movesInto m es.length vs)
  pure result

end MojoGrimoire.Interp
