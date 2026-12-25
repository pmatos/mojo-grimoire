import MojoGrimoire.Core.Number

/-!
Origins: the places that a pointer may point to, as its type names them
(#1822).

An origin is a set of places. Each is a variable and the path from it to a
part of its value, such as `origin_of(a.n)`. The position of an element is no
part of the path: every element of the list `xs` has the same origin, and
an array's elements have that of the array. The elements of a list
are not in the origin of the list, since the list may leave them behind when
it grows, and neither is the value that an `Optional` holds. A type may also
name the origin of memory that no variable holds.
-/

namespace MojoGrimoire.Core

/-- The names that the origin of a function's result may have beside the
parameters (#1903): the reference leads to memory that no variable is known
to hold, `-> ref[MutUntrackedOrigin] T`, and may change it or not. The last
is `sharedOrigin`. -/
def untrackedResults : List String := ["MutUntrackedOrigin", "ImmUntrackedOrigin", "$shared"]

/-- The name in the origin of a result that lets a program change what the
reference leads to, also through a parameter that is only read (#1822). Only
a type of the library has it, `MojoGrimoire.Core.sharedOwner`. -/
def sharedOrigin : String := "$shared"

/-- Whether a reference whose origin has the names `os` may only be read,
whatever is passed. -/
def readsUntracked (os : List String) : Bool := os.contains "ImmUntrackedOrigin"

/-- What an index in an origin, `xs[i + 1]`, takes from the program. The index is checked and never runs, so
nothing else of it is kept. `value` is a variable or the field of one, `element` an element of one, and `result` what
the function `function` of the program returns: each has to be a number. `mention` is a value of any type, as an
argument of a function is. -/
inductive IndexPart where
  | value (path : List String)
  | element (path : List String)
  | result (function : String)
  | mention (path : List String)
  deriving DecidableEq, Repr

/-- A step from a value to a part of it, as an origin names the part: a field,
or an element of a list. A program may
write four more, which the types of its variables replace by those
(`MojoGrimoire.Check.OriginEnv`): `index` is a subscript of a list or an
array by a number, `indexBy` one by an index with the parts `parts`, `pointee` the place that a pointer names, `p[]`,
and `origin` the origin of a pointer or a view, `p.origin`. `mut can` leads to no part: it is
the same place, which may be changed only when `can` holds, as the bound of an
origin parameter says (`Origin[mut=True]`). -/
inductive OriginStep where
  | field (name : String)
  | element
  | index
  | indexBy (parts : List IndexPart)
  | pointee
  | origin
  | mut (can : Bool)
  deriving DecidableEq, Repr

/-- One place of an origin: a part of the variable `root`. -/
structure OriginPart where
  root : String
  steps : List OriginStep := []
  deriving DecidableEq, Repr

/-- The name of a variable stands for the whole of it. -/
instance : Coe String OriginPart := ⟨fun x => { root := x }⟩

/-- Whether a pointer may change what it points to: `changing` is Mojo's
`MutPointer`, `reading` its `ImmPointer`. `same xs` leaves it to what the
caller passes for the parameters `xs`, or to the origin parameters `xs`: it
may when it may change each. `inferred` leaves it to the place that the pointer is made of. -/
inductive PointerKind where
  | changing
  | reading
  | same (parameters : List String)
  | inferred
  deriving DecidableEq, Repr

/-- The origin that a pointer's type has: the places in `parts`, in the order
of `OriginPart.lt` and each once. `untracked`, `any` and `static` name
memory of no variable, and `open`, Mojo's `_`, leaves the origin to the value. -/
inductive PointerOrigin where
  | parts (places : List OriginPart)
  | untracked
  | any
  | static
  | «open»
  deriving DecidableEq, Repr

/-- The text that puts the places of an origin in order. -/
def OriginStep.key : OriginStep → String
  | .field f => "." ++ f
  | .element => "[]"
  | .index | .indexBy _ => "[i]"
  | .pointee => "[*]"
  | .origin => ".origin"
  | .mut can => if can then ".mut" else ".imm"

/-- The text that puts the places of an origin in order. -/
def OriginPart.key (p : OriginPart) : String := p.root ++ String.join (p.steps.map (·.key))

/-- The place `p` added to the places `ps`, which are in order, unless it is
there. -/
def OriginPart.insert (p : OriginPart) : List OriginPart → List OriginPart
  | [] => [p]
  | q :: qs => if p == q then q :: qs else if p.key < q.key then p :: q :: qs else q :: p.insert qs

/-- The origin of the places `ps`. -/
def PointerOrigin.of (ps : List OriginPart) : PointerOrigin := .parts (ps.foldr OriginPart.insert [])

/-- The places that the origin names. -/
def PointerOrigin.places : PointerOrigin → List OriginPart
  | .parts ps => ps
  | _ => []

/-- The place `p` as its origin names it, with nothing said of its changes. -/
def OriginPart.bare (p : OriginPart) : OriginPart :=
  { p with steps := p.steps.filter fun s => !(s matches .mut _) }

/-- Whether the place `p` is the place `q` or a part of it, whatever each says of
changes. The parts of an element of a list are none of the origin of the elements, `origin_of(xs[0])`. -/
def OriginPart.within (p q : OriginPart) : Bool :=
  let (p, q) := (p.bare, q.bare)
  p.root == q.root && q.steps.isPrefixOf p.steps &&
    let rest := p.steps.drop q.steps.length
    rest.isEmpty || (rest.all (· matches .field _) && !(q.steps.getLast? matches some .element))

/-- What the origin itself says of changes to the place `p`, if anything. -/
def OriginPart.canChange? (p : OriginPart) : Option Bool :=
  p.steps.findSome? fun | .mut can => some can | _ => none

/-- The variables that the places `ps` are parts of. -/
def originRoots (ps : List OriginPart) : List String := ps.map (·.root)

/-- The name that stands for the origin of what is passed for the parameter
`x`, or for the origin parameter `x`. No variable has it. -/
def openRoot (x : String) : String := "$" ++ x ++ "$origin"

/-- The parameter whose origin the name `x` stands for (`openRoot`), if it
stands for one. -/
def originName? (x : String) : Option String :=
  if x.startsWith "$" && x.endsWith "$origin" then some ((x.drop 1).dropEnd 7).toString else none

/-- The place of what a call takes over and has destroyed: a pointer to it
points to nothing. No variable has this name. -/
def consumedRoot : String := "$consumed"

/-- Whether `x` stands for an origin that a caller gives (`openRoot`). -/
def isOpenRoot (x : String) : Bool := (originName? x).isSome

/-- What a pointer to one of two targets may do: it changes them when both
pointers do. -/
def PointerKind.join : PointerKind → PointerKind → PointerKind
  | .changing, k | k, .changing => k
  | .same xs, .same ys => .same (ys.foldl (fun xs y => if xs.contains y then xs else insert y xs) xs)
  | k, l => if k == l then k else .reading
where
  /-- The name `y` among the names `xs`, which are in order. -/
  insert (y : String) : List String → List String
    | [] => [y]
    | x :: xs => if y < x then y :: x :: xs else x :: insert y xs

/-- The origin of a pointer to a target of `a` or of `b`. -/
def PointerOrigin.join : PointerOrigin → PointerOrigin → PointerOrigin
  | .parts ps, .parts qs => .of (ps ++ qs)
  | .untracked, b => b
  | a, .untracked => a
  | a, b => if a == b then a else .any

end MojoGrimoire.Core
