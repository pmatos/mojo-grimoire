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
struct in order of a type for which `edge` holds, with the structs `done`
whose search ended without one. The compiler searches so when it asks
whether a struct can be destroyed, moved or copied trivially, and
rejects the struct it enters again (#1394). A struct in `done` is skipped: it reaches
no struct of `stack`, or its search would have entered that struct again
through it, so the search stays linear in the program (#1401).

Each step adds a struct of the program not in `stack`, except perhaps the
last, which adds a name that the program does not declare, which leads
nowhere. So as many steps as the program has structs, and one more, end
it. A search that runs out of fuel gives `v`: it never accepts a field it
has not finished searching. -/
def reentered (prog : Program) (edge : Ty → Bool) :
    Nat → List Name → List Name → Name → Option Name × List Name
  | 0, _, done, v => (some v, done)
  | fuel + 1, stack, done, v =>
    if stack.contains v then (some v, done)
    else if done.contains v then (none, done)
    else
      let r := (successors prog edge v).foldl (fun acc u =>
        match acc with
        | (some w, d) => (some w, d)
        | (none, d) => reentered prog edge fuel (v :: stack) d u) (none, done)
      match r with
      | (some w, d) => (some w, d)
      | (none, d) => (none, v :: d)

/-- The struct on a cycle of fields that the compiler rejects when the
struct `s` asks whether its field of type `t` can be moved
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
  | .struct v =>
    if throughList t then none
    else (reentered prog (!throughList ·) (prog.structs.length + 1) [s] [] v).1
  | _ => none

/-- Whether a field of type `t` leads to a struct that declares
`__deinit__`: such a struct is not destroyed trivially, whatever it
holds. -/
def leadsToDeinit (prog : Program) (t : Ty) : Bool :=
  match elemBase t with
  | .struct v => (findStruct prog v).any (·.deinit.isSome)
  | _ => false

/-- The struct on a cycle of fields that the compiler rejects when the
struct `sd` asks whether its field of type `t` can be destroyed
trivially. The search is that of `cycleThrough`, but it enters no struct
that declares `__deinit__`, and a struct that declares one asks
nothing: such a struct is not destroyed trivially. Its cycle is found
later, when it asks whether it can be moved trivially (`cycleThrough`,
#1401). -/
def deinitCycle (prog : Program) (sd : StructDecl) (t : Ty) : Option Name :=
  if sd.deinit.isSome || leadsToDeinit prog t then none
  else match elemBase t with
    | .struct v =>
      if throughList t then none
      else (reentered prog (fun u => !throughList u && !leadsToDeinit prog u)
        (prog.structs.length + 1) [sd.name] [] v).1
    | _ => none

/-- The program where an `Optional` holds its value by value, which its struct
keeps in a list. -/
def withOptionalValues (prog : Program) : Program :=
  { prog with index := .mk none, structs := prog.structs.map fun sd =>
      if !isOptionalName sd.name then sd else
      { sd with fields := sd.fields.map fun
        | (x, .list t) => (x, t)
        | f => f } }

/-- The struct on a cycle of fields through an `Optional` that the struct `sd`
starts: an `Optional` of a struct holds it as a field does (`cycleThrough`). -/
def optionalCycle (prog : Program) (sd : StructDecl) : Option Name :=
  let optional (t : Ty) : Bool := match t with
    | .struct s => isOptionalName s
    | _ => false
  if !sd.fields.any (optional ·.2) then none else
  let prog := withOptionalValues prog
  (sd.fields.filter (optional ·.2)).findSome? (cycleThrough prog sd.name ·.2)

/-- The struct on a cycle of fields that the compiler rejects when the copy
initializer it synthesizes after `__init__` asks whether a field of type
`t` can be copied trivially: only a field that holds an
`ImplicitlyCopyable` struct by value asks. The search from that struct
(`reentered`) enters only structs that can be copied, through fields not
through a list: a struct that cannot be copied, or a list, is not copied
trivially, whatever it holds. The struct that declares the field is not
on the search's path, so it is the one entered again only from a struct
it holds (#1401). -/
def copyCycle (prog : Program) (t : Ty) : Option Name :=
  match t with
  | .struct v =>
    if copyingOf prog t != .implicit then none
    else (reentered prog (fun u => !throughList u && copyingOf prog u != .none)
      (prog.structs.length + 1) [] [] v).1
  | _ => none

end MojoGrimoire.Check
