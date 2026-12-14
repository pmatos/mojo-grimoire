import MojoGrimoire.Check.Env

/-!
The cycles of fields that a struct cannot hold: which structs the fields
of a struct lead to, and which cycles of them have no finite layout.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether a field of type `t` holds the struct it reaches through a list:
some list wraps it, under any number of arrays and lists. -/
def throughList : Ty → Bool
  | .list _ => true
  | .array t _ => throughList t
  | _ => false

/-- The structs that the fields of the struct `u` lead to, each the struct
of a field's element type, through the fields of a type `t` for which
`edge t` holds. -/
def successors (prog : Program) (edge : Ty → Bool) (u : Name) : List Name :=
  (findStruct prog u).elim [] fun sd => sd.fields.filterMap fun (_, t) =>
    match elemBase t with
    | .struct v => if edge t then some v else none
    | _ => none

/-- The first struct that a search from the struct `v` enters a second
time, given the structs `stack` it is within, along the fields of each
struct in order, none of them through a list, with the structs `done`
whose search ended without one. The compiler searches so when it asks
whether a struct can be destroyed or moved trivially, and rejects the
struct it enters again (#1394). A struct in `done` is skipped: it reaches
no struct of `stack`, or its search would have entered that struct again
through it, so the search stays linear in the program (#1401).

Each step adds a struct of the program not in `stack`, except perhaps the
last, which adds a name that the program does not declare, which leads
nowhere. So as many steps as the program has structs, and one more, end
it. A search that runs out of fuel gives `v`: it never accepts a field it
has not finished searching. -/
def reentered (prog : Program) : Nat → List Name → List Name → Name → Option Name × List Name
  | 0, _, done, v => (some v, done)
  | fuel + 1, stack, done, v =>
    if stack.contains v then (some v, done)
    else if done.contains v then (none, done)
    else
      let r := (successors prog (!throughList ·) v).foldl (fun acc u =>
        match acc with
        | (some w, d) => (some w, d)
        | (none, d) => reentered prog fuel (v :: stack) d u) (none, done)
      match r with
      | (some w, d) => (some w, d)
      | (none, d) => (none, v :: d)

/-- The struct on a cycle of fields that the compiler rejects when the
struct `s` asks whether its field of type `t` can be destroyed or moved
trivially:
the first that the search from the struct of the field's element type
enters again (`reentered`). A field leads to the struct of its element
type, and a field through a list leads nowhere, since a list's elements
need not be destroyed trivially. A cycle with no field through a list is
rejected: a struct that holds itself directly, or through arrays, has no
finite layout. A cycle with a field through a list has a finite layout;
the resolution of struct declarations (`resolveStruct`) may still reject
a `@fieldwise_init` struct on it. Every cycle of direct fields is
rejected, which keeps finite each walk over the direct fields of
structs, such as the blank of a struct in the interpreter. -/
def cycleThrough (prog : Program) (s : Name) (t : Ty) : Option Name :=
  match elemBase t with
  | .struct v => if throughList t then none else (reentered prog (prog.structs.length + 1) [s] [] v).1
  | _ => none

end MojoGrimoire.Check
