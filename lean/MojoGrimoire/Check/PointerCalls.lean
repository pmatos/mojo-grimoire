import MojoGrimoire.Check.Change
import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.PointerValid
import MojoGrimoire.Check.SharedOrigin

/-!
The changes that a call may make through the pointers that it is given
(#1822).

The type of a value names the places that the pointers in it may change. A
call that is given such a value, as an argument or as its receiver and by any
convention, may change each of these places as a whole, whatever its body does:
it invalidates the references into the elements of a list that the place holds.
A pointer that only reads changes nothing, and neither does a view of
elements that hold no list. The copy of a value and its move are calls too, unless they
copy its bits or the value passes in registers. A few operations of the library look only
at the pointer itself (`looksOnly`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The places that the pointers in a value of the type `t` may change. -/
def reachedPlaces (t : Ty) : List Place :=
  if !holdsPointer t then [] else
  ((pointedParts t).filterMap fun (k, q) =>
    if k == .reading || q.root == consumedRoot then none else some q.place).eraseDups

/-- The places that the operand `e`, of the type `t`, lets a call change: those that the pointers in it
name, and the elements that a view shows, when they may hold a list. -/
def reachedBy (prog : Program) (t : Ty) (e : Expr) : CheckM (List Place) := do
  -- An empty list holds no pointer.
  if e matches .list _ [] then return []
  if holdsPointer t then
    pure (reachedPlaces ((exprTyAt prog (scopeOrigins prog (← get).vars) e).getD t))
  else match t with
    | .listIter u (.view _) =>
      if isTextSpan t || byValueIn prog u || u == .string then return []
      match exprAt prog (scopeOrigins prog (← get).vars) e with
      | some l => pure (if l.kind == .reading then [] else l.origin.places.map (·.place))
      | none => pure []
    | _ => pure []

/-- The shape of the place `q` as it is written, where the list that a loop visits stands for its elements. -/
def fieldShape : Place → Shape
  | .field q f => ((fieldShape q).1, (fieldShape q).2 ++ [.field f])
  | .index q _ => ((fieldShape q).1, (fieldShape q).2 ++ [.listElem])
  | q => ((splitPlace q).1, [])

/-- Records the changes that an operation given a value of the type `t`, the
operand `e`, may make (`reachedBy`). -/
def reachThrough (prog : Program) (t : Ty) (e : Expr) : CheckM Unit := do
  for q in ← reachedBy prog t e do
    if (← typedPrefix prog q) == q then changePlace prog q else
      -- A field of each element that a loop visits is none of the list: the change is one of such a field.
      let m := fieldShape q
      let ns ← invalidatedBy m
      modify fun s => { s with stale := union s.stale ns, changes := s.changes.push m }

/-- Whether a value of the type `t` is a pointer, or a view that names its origin, that only
reads. -/
def readsOnly (t : Ty) : Bool := t matches .listIter _ (.pointer .reading _) | .listIter _ (.held .reading _)

/-- Whether each value that one of the type `t` holds has the property `ok`, which a type that is no
struct of the program's own answers itself, looking `n` structs deep: a struct is asked with `own`,
which gives its answer, or none to ask its fields. -/
def partsHave (prog : Program) (own : StructDecl → Option Bool) (listed : Bool) : Nat → Ty → Bool
  | _, .num _ | _, .bool | _, .fn .. | _, .noneType | _, .listIter .. => true
  | n + 1, .array t _ => listed && partsHave prog own listed n t
  | n + 1, .struct s => (dataStruct prog s).any fun sd => (own sd).getD (sd.fields.all fun (_, t) =>
      partsHave prog own listed n (match t with | .list u => if isOptionalName s then u else t | t => t))
  | _, _ => false

/-- Whether a copy of a value of the type `t` copies its bits. -/
def copiesBits (prog : Program) : Ty → Bool :=
  partsHave prog (fun sd => if sd.copyInit.isSome then some false else none) true (prog.structs.length + 1)

/-- Whether a value of the type `t` passes in registers: a tuple or an optional value does when each
value in it does, and another struct when it says so. -/
def movesInRegisters (prog : Program) : Ty → Bool :=
  partsHave prog (fun sd => if isTupleName sd.name || isOptionalName sd.name then none
    else some (passedInRegisters sd)) false (prog.structs.length + 1)

/-- Whether `t` is the type of an iterator over the elements of a list, an array or a view (#1825),
which passes in registers and whose steps only read the pointer that it holds. -/
def walksElements : Ty → Bool
  | .struct s => s.startsWith "_ListIter[" || s.startsWith "_ReversedIter["
  | _ => false

/-- Whether the implicit copy of a value of the type `t` is a call: a copy that does more than copy
its bits, and one of a value that passes in registers, unless its struct
is `TrivialRegisterPassable`. -/
def copyCalls (prog : Program) (t : Ty) : Bool :=
  match t with
  | .struct s => if walksElements t then false else if movesInRegisters prog t then !(dataStruct prog s).any (·.registerPassable) else !copiesBits prog t
  | _ => false

/-- Whether the move `p^` of a value of the type `t` is a call: one that does
not pass in registers. -/
def moveCalls (prog : Program) (t : Ty) : Bool :=
  match t with
  | .struct _ => !walksElements t && !movesInRegisters prog t
  | .list _ | .array .. => true
  | _ => false

/-- Whether the method `m` stores its argument in the dictionary of the type `t`, as `d[k] = v` and
`d.setdefault(k, v)` do: `v` may be a pointer to what the values of `d` point to. The other methods of a dictionary
that take one, such as `d.get(k, v)` and `d.update(e)`, may not be given such a pointer. -/
def storesValue (t : Ty) (m : Name) : Bool :=
  match t with
  | .struct s => genericOf? (heldStruct s) == some "Dict" && (m == "__setitem__" || m == "setdefault")
  | _ => false

/-- The locations `locs` that the call of `f` with the parameters `ps` passes. In `d[k] = v` the pointers that `d`
holds already are none of them, as the call only stores `v` (`storesValue`). -/
def callLocations (f : Name) (ps : List Param) (locs : List PassedLoc) : List PassedLoc :=
  let locs := locs.map (·.passedTo f)
  match ps with
  | p :: _ =>
    if holdsPointer p.ty && storesValue p.ty "__setitem__" && (f.splitOn ".__setitem__").length > 1 then
      locs.filter fun l => !(l.pointed && l.param == p.name)
    else locs
  | [] => locs

/-- Whether the method `m` of a value of the type `t` changes nothing through that value: it reads the
pointer or the view alone, or, for `append` and `insert`, stores a value. What the pointer or the view
leads to may still hold pointers of its own, which count (`reachedCall`). -/
def looksOnly (t : Ty) (m : Name) : Bool :=
  match t with
  | .listIter _ (.pointer ..) => pointerOnly m
  | .listIter _ (.held ..) => m == heldShown
  | .listIter _ (.view _) => makesHeld m || (sliceOf m).isSome ||
      ["__iter__", "$walked", "$positions", "$element", "__getitem__", "__len__", "__bool__", "unsafe_ptr", "as_imm", "unsafe_get", "__eq__", "__ne__"].contains m
  | .list _ => m == "append" || m == "insert" || m == viewHeld
  | t => isTupleTy t && m == "__len__" || walksElements t && ["$more", "$show", "$read", "$take"].contains m

/-- The places that a call with the parameters `prms` may change through the
pointers in its arguments (`reachedBy`). -/
def reachedArgs (prog : Program) : List Param → List Expr → CheckM (List Place)
  | prm :: prms, a :: args => do
    pure ((← reachedBy prog prm.ty a) ++ (← reachedArgs prog prms args))
  | _, _ => pure []

/-- Whether `e` makes an iterator (#1825) by its initializer, which only stores the pointers that it is
given. One that a function is given was converted to its own type once more. -/
def makesIterator : Expr → Bool
  | .list t [.call f _] => walksValues t && walksValues (.struct f)
  | _ => false

/-- The places that the call of `callee` may change through the pointers in its arguments
(`reachedArgs`). To make an iterator changes nothing through a pointer to what it walks and through
an iterator below it that is made for it. The one that `take_items` gives is the exception: to make
it is to change the dictionary. -/
def reachedByCall (prog : Program) (callee : Name) (prms : List Param) (args : List Expr) : CheckM (List Place) :=
  if !walksValues (.struct callee) || callee.startsWith "_TakeEntryIter[" then reachedArgs prog prms args else
  let given := (prms.zip args).filter fun (prm, a) => !makesIterator a &&
    match prm.ty with
    | .listIter t (.pointer ..) => walksValues t
    | _ => true
  reachedArgs prog (given.map (·.1)) (given.map (·.2))

/-- The places that the method `m` of a value of the type `t`, the operand
`e`, may change through the pointers in that value: all of them, or only
those of what it leads to (`looksOnly`). -/
def reachedReceiver (prog : Program) (t : Ty) (m : Name) (e : Expr) : CheckM (List Place) := do
  unless looksOnly t m do return ← reachedBy prog t e
  if m == "__iter__" then return []
  match t, exprTyAt prog (scopeOrigins prog (← get).vars) e with
  | .listIter .., some (.listIter u _) => pure (reachedPlaces u)
  | _, _ => pure []

/-- Records the changes of the call that gives an element of the list, array or view in the place `p`,
of the type `t`. -/
def reachedElement (prog : Program) (t : Option Ty) (p : Place) : CheckM Unit := do
  if let some t := t then
    if holdsPointer t && t matches .list _ | .array .. | .listIter _ (.view _) then
      for q in ← reachedReceiver prog t "__getitem__" (.place p) do changePlace prog q

/-- The places that the call of the method `m`, with the signature `sig`, on the
place `p` of the type `t` may change through the pointers in the receiver
and in the arguments `args`. -/
def reachedCall (prog : Program) (t : Ty) (m : Name) (sig : Signature) (p : Place) (args : List Expr) :
    CheckM (List Place) := do
  let own ← reachedReceiver prog t m (.place p)
  if looksOnly t m then pure own else pure (own ++ (← reachedArgs prog sig.params args))

/-- Records the changes of making a value of the type `t` of `e`: a pointer that only reads is made
of one that may change its target by a call. -/
def convertPointer (prog : Program) (t : Ty) (e : Expr) : CheckM Unit := do
  if readsOnly t then
    if let some u := exprTyAt prog (scopeOrigins prog (← get).vars) e then
      unless readsOnly u do reachThrough prog u e

/-- The type `t` of the value of `e`, whose making is a call when `calls` says so of `t`: what its
pointers lead to is changed then (`reachThrough`), but not by `makesIterator`. -/
def reachWhen (prog : Program) (e : Expr) (t : Ty) (calls : Ty → Bool := fun _ => true) : CheckM Ty := do
  if calls t && !makesIterator e then reachThrough prog t e
  pure t

/-- The type of a pointer, or of a struct that holds one, written as `t` and made of `e`, whose type
`value` gives. `misfit` reports a struct that names no origin, which nothing converts to. -/
def heldValue (prog : Program) (t : Ty) (e : Expr) (misfit value : CheckM Ty) : CheckM Ty := do
  if let .struct s := t then
    if (heldParts s).2.isEmpty then return ← misfit
  rejectTypeName prog t
  if let .struct s := t then
    unless reachesHeld prog s do throw (.noMatchingInit t)
  let t ← givenPointer t (← value) e
  convertPointer prog t e
  pure t

/-- The places that making the parameters `prms` of the arguments `args` may
change, before the call: the copy of a place for a `var` parameter
(`copyCalls`), and that of a pointer which may change its target into one that
only reads. -/
def preparedArgs (prog : Program) : List Param → List Expr → CheckM (List Place)
  | prm :: prms, a :: args => do
    let rest ← preparedArgs prog prms args
    if !holdsPointer prm.ty then return rest
    let copied := (prm.conv == .owned || prm.conv == .deinit) && a matches .place _ && copyCalls prog prm.ty
    if readsOnly prm.ty || copied then pure ((← reachedBy prog prm.ty a) ++ rest) else pure rest
  | _, _ => pure []

/-- Records the changes that making the arguments of a call may make (`preparedArgs`). -/
def prepareArgs (prog : Program) (prms : List Param) (args : List Expr) : CheckM Unit := do
  for q in ← preparedArgs prog prms args do changePlace prog q

end MojoGrimoire.Check
