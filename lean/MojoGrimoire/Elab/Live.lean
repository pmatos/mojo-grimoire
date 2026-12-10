import MojoGrimoire.Check.State

/-!
The uses, moves and liveness that ASAP elaboration needs.

Mojo destroys each value as soon as possible: right after its last use.
Elaboration finds those points with a liveness analysis that runs backwards
through each block. The unit it tracks is a slot: a variable, except for
`self` in a `__deinit__` and a `deinit` parameter of a method, whose fields
are slots of their own, since Mojo destroys the fields of a value being
destroyed one by one, each after its own last use (#842). A field that the
body assigns is a slot of its own too (`parts`), in any function: an assignment replaces the field's value, so
the old value dies at its last use, which may lie before the assignment
(#396). A use of a field is a use of the variable and of each slot it may
hold; a use of the variable whole is a use of every slot in it. A
reference bound with `ref` is no slot: a use of it is a use
of every slot it may point into, while binding it is not a use of a bare or
field place it only locates, so an unused binding keeps nothing alive. A
subscript or `q^` on the way is read, as the compiler reads it. A `mut`
parameter is live at every exit, since the caller reads it (#251), and so
is a field of one that the body assigns.

The checker forbids a declaration that hides a variable in scope, so a name
denotes one variable within its lexical scope. The slots that die after a
simple statement follow from the slots it uses, moves and defines (`dying`).
Elaboration drops struct values, lists and arrays of them (`needsDrop`),
and hidden slots that must live as long as a reference into them.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The slots of a function: `fieldwise` maps each parameter that dies in
it, `self` in a `__deinit__` or a `deinit` parameter of a method, to its
fields, which are slots of their own (#842). `parts` are the proper parts
of a variable that the body assigns, each a slot of its own, in the order of the fields of their
structs (#396). `aliases` maps each reference bound with `ref` to the slots
it may point into, and `binds` to the places themselves, with each
reference among them replaced by the places it may point into. `kept` holds
the `mut` parameters, `self` among them, whose values are dropped: the
caller reads them once the function returns, so they are live at every exit
(#251); so are the assigned parts of a `mut` or `out` parameter. -/
structure Slots where
  fieldwise : List (Name × List Name)
  parts : List Place
  aliases : List (Name × List Place)
  binds : List (Name × List Place)
  kept : List Place

/-- How the place `q` lies relative to the slot `p`: `q` is `p` or a part
of it, or `p` is a part of `q`. -/
def placeOverlaps (p q : Place) : Bool :=
  let (x, a) := splitPlace p
  let (y, b) := splitPlace q
  x == y && (a.isPrefixOf b || b.isPrefixOf a)

/-- Whether the slot `q` is strictly below the slot `p`: a part of it, not
it. -/
def belowPlace (p q : Place) : Bool :=
  let (x, a) := splitPlace p
  let (y, b) := splitPlace q
  x == y && a != b && a.isPrefixOf b

/-- A place is not below itself. -/
@[simp] theorem belowPlace_self (p : Place) : belowPlace p p = false := by
  unfold belowPlace
  cases splitPlace p with
  | mk x a => simp

/-- The assigned parts of the variable `x`, in field order. -/
def Slots.partsUnder (sl : Slots) (x : Name) : List Place :=
  sl.parts.filter fun q => (splitPlace q).1 == x

/-- The slots that a use of the place `p` touches: the slot of its variable,
or, for a parameter that dies field by field, the slot of the field it is
in, or every field's slot for the parameter itself, and then every
assigned part that holds `p` or lies in it. A use through a reference
touches every slot it may point into, so that they live as long as it is
used. -/
def Slots.of (sl : Slots) (p : Place) : List Place :=
  match sl.aliases.lookup (splitPlace p).1 with
  | some os => os
  | none =>
    match sl.fieldwise.lookup (splitPlace p).1, splitPlace p with
    | some fs, (x, []) => fs.map (.field (.var x) ·)
    | some _, (x, f :: _) => [.field (.var x) f]
    | _, (x, _) => .var x :: sl.parts.filter (placeOverlaps p)

/-- Whether `p` is the assigned part `q`, whatever its `p^` or index on the
way: the place of its variable and path. -/
def Slots.isPart (sl : Slots) (p : Place) : Bool :=
  sl.parts.any fun q => splitPlace q == splitPlace p

/-- The place of the slot `p` itself, without a `p^` on the way. -/
def slotPlace (p : Place) : Place :=
  partPlace (splitPlace p).1 (splitPlace p).2

/-- Whether the place `p` is a slot, so that transferring it or assigning to
it moves or defines the slot: a whole variable, a field of a parameter that
dies field by field, or a proper part that the body assigns. A reference is
not a slot: assigning to it writes through it. -/
def Slots.isSlot (sl : Slots) (p : Place) : Bool :=
  if (sl.aliases.lookup (splitPlace p).1).isSome then false else
  match sl.fieldwise.lookup (splitPlace p).1, p with
  | some _, .var _ => false
  | some _, .field (.var _) _ => true
  | _, .var _ => true
  | _, _ => !splitPlace.indexed p && sl.isPart p

/-- The slots that an assignment to the slot `p` defines: `p` and the
assigned parts below it. -/
def Slots.defines (sl : Slots) (p : Place) : List Place :=
  p :: sl.parts.filter (belowPlace p ·)

/-- The slots that hold an assignment to the proper part `p` while it
writes: the variable and the assigned parts above it; none for a field of
a variable that dies field by field, which is a slot of its own. -/
def Slots.above (sl : Slots) (p : Place) : List Place :=
  if (splitPlace p).2.isEmpty || (sl.fieldwise.lookup (splitPlace p).1).isSome then [] else
    .var (splitPlace p).1 :: sl.parts.filter fun q => belowPlace q p

/-- The slots that a transfer of `p` moves away: the slot itself and the
assigned parts below it. -/
def Slots.movesOf (sl : Slots) (p : Place) : List Place :=
  sl.defines (slotPlace p)

/-- The slots of a transfer of `p` for liveness: those it moves away whole,
every field's slot for a parameter that dies field by field, or, with
`partsOnly`, those that may hold no value once it moves a proper part,
whose drops then check the slot first. -/
def transferSlots (sl : Slots) (p : Place) (partsOnly := false) : List Place :=
  if sl.isSlot p then
    if partsOnly && (splitPlace p).2.isEmpty then [] else sl.movesOf p
  else if partsOnly || (sl.fieldwise.lookup (splitPlace p).1).isSome && (splitPlace p).2.isEmpty then
    sl.of p
  else []

/-- The slots of `a` that are not in `b`. -/
def diff (a b : List Place) : List Place := a.filter (!b.contains ·)

mutual
/-- The slots that the index expressions of the place `p` use. -/
def indexUses (sl : Slots) : Place → List Place
  | .var _ => []
  | .field p _ => indexUses sl p
  | .index p i => union (indexUses sl p) (diff (uses sl i) (tempsIn i))
  | .transferred p => indexUses sl p

/-- The slots that the expression `e` uses. A place uses its own slot and
those its index expressions use; a temporary its hidden variable too. -/
def uses (sl : Slots) : Expr → List Place
  | .int _ | .bool _ | .str _ => []
  | .place p | .transfer p | .copy p => union (sl.of p) (indexUses sl p)
  | .call _ args => usesList sl args
  | .method p _ args => union (union (sl.of p) (indexUses sl p)) (usesList sl args)
  | .unary _ a => uses sl a
  | .binary _ a b => union (uses sl a) (uses sl b)
  | .list _ es | .listInit _ es => usesList sl es
  | .withDrops e _ _ _ => uses sl e
  | .temp x e => union (sl.of (.var x)) (uses sl e)

/-- The slots that the expressions `es` use. -/
def usesList (sl : Slots) : List Expr → List Place
  | [] => []
  | e :: es => union (uses sl e) (usesList sl es)
end

/-- The slots that the binding `ref x = e` uses. Binding a reference to a
bare or field place only locates it, so an unused binding keeps nothing
alive: the place dies at its previous last use, as the compiler destroys
any value whose last use came earlier. A place reached through an element
of a list or an array is read by the subscript that locates it, and one
reached through `p^.f` reads `p`, as the compiler borrows it there; both
use the value the place starts from, as do the expressions of its
indices. Any other expression is evaluated as usual, and uses what it
reads. -/
def bindUses (sl : Slots) : Expr → List Place
  | .place p => if splitPlace.indexed p || throughTransfer p then uses sl (.place p) else []
  | e => uses sl e

mutual
/-- The whole-slot or proper-part transfers in indices of `p` (see `moves`). -/
def indexMoves (sl : Slots) (p : Place) (partsOnly := false) : List Place :=
  match p with
  | .var _ => []
  | .field p _ => indexMoves sl p partsOnly
  | .index p i => union (indexMoves sl p partsOnly) (moves sl i partsOnly)
  | .transferred p => indexMoves sl p partsOnly

/-- The slots that the expression `e` moves away whole, with `p^` of a
whole slot. With `partsOnly`, it reports the slots of transferred proper
parts: after such a move the slot may hold no value to destroy. -/
def moves (sl : Slots) (e : Expr) (partsOnly := false) : List Place :=
  match e with
  | .int _ | .bool _ | .str _ => []
  | .transfer p =>
    union (transferSlots sl p partsOnly) (indexMoves sl p partsOnly)
  | .place p | .copy p => indexMoves sl p partsOnly
  | .call _ args => movesList sl args partsOnly
  | .method p _ args => union (indexMoves sl p partsOnly) (movesList sl args partsOnly)
  | .unary _ a => moves sl a partsOnly
  | .binary _ a b => union (moves sl a partsOnly) (moves sl b partsOnly)
  | .list _ es | .listInit _ es => movesList sl es partsOnly
  | .withDrops e _ _ _ | .temp _ e => moves sl e partsOnly

/-- The whole-slot or proper-part transfers among `es` (see `moves`). -/
def movesList (sl : Slots) (es : List Expr) (partsOnly := false) : List Place :=
  match es with
  | [] => []
  | e :: es => union (moves sl e partsOnly) (movesList sl es partsOnly)
end

/-- The slots that an optional expression uses. -/
def usesOpt (sl : Slots) : Option Expr → List Place
  | some e => uses sl e
  | none => []

/-- The slots defined by a declaration with an initial value or an assignment
to a slot: the slot and the assigned parts below it. -/
def defs (sl : Slots) : Stmt → List Place
  | .decl x _ (some _) => .var x :: sl.partsUnder x
  | .assign p _ => if sl.isSlot p then sl.defines p else []
  | _ => []

/-- Whether locating the place `p` reads a value: through an element, whose
subscript reads the list, array or `Int` it indexes, or through `q^`, which
borrows `q`. A bare variable or a field of one is only located. -/
def locatedReads : Place → Bool
  | .var _ => false
  | .field p _ => locatedReads p
  | .index _ _ => true
  | .transferred _ => true

/-- The slots that a place on a line of its own uses (`locatedReads`): the
slots its index expressions use, and the value it reads where locating it
reads one. -/
def locatedUses (sl : Slots) (p : Place) : List Place :=
  union (if locatedReads p then sl.of p else []) (indexUses sl p)

/-- The slots that the simple statement `s` uses. An assignment to a part of
a slot uses the slot. A `ref` binding uses only what its expression
evaluates, not the place it binds (`bindUses`). A place on a line of its
own uses only what locating it reads (`locatedUses`). -/
def usesStmt (sl : Slots) : Stmt → List Place
  | .decl _ _ init => usesOpt sl init
  | .refDecl _ e => bindUses sl e
  | .assign p e =>
    if sl.isSlot p then union (uses sl e) (sl.above p)
    else union (uses sl e) (union (sl.of p) (indexUses sl p))
  | .expr (.place p) => locatedUses sl p
  | .expr e | .discard e => uses sl e
  | .print args => usesList sl args
  | _ => []

/-- The whole-slot or proper-part transfers in the simple statement `s`. A
place on a line of its own, and `p^` there, move nothing: only their index
expressions transfer. -/
def movesStmt (sl : Slots) (s : Stmt) (partsOnly := false) : List Place :=
  match s with
  | .decl _ _ (some e) | .refDecl _ e | .discard e => moves sl e partsOnly
  | .expr (.place p) | .expr (.transfer p) => indexMoves sl p partsOnly
  | .expr e => moves sl e partsOnly
  | .assign p e => union (moves sl e partsOnly) (indexMoves sl p partsOnly)
  | .print args => movesList sl args partsOnly
  | _ => []

/-- The slots that a set of places destroyed together destroys as well:
those among them and the assigned parts they hold. -/
def underAny (gone : List Place) (q : Place) : Bool :=
  gone.any fun g => g == q || belowPlace g q

/-- The slots that die right after the simple statement `s`, given the
slots `gone` that its expressions destroy or consume, and the slots `after`
live after it: those it uses but neither moves away nor leaves in `gone`,
and those it defines, unless they are live. `gone` holds values that die
before `s` defines anything, so it never holds the value that `s` defines,
even when an assignment destroys or consumes the old value of the slot it
assigns. A place that a destroyed place holds dies with it. -/
def dying (sl : Slots) (s : Stmt) (gone after : List Place) : List Place :=
  let used := (diff (usesStmt sl s) (union (movesStmt sl s) gone)).filter
    fun q => !underAny gone q
  diff (union used (defs sl s)) after

mutual
/-- The slots that the statement `s` assigns on every path through it: the
slots an assignment defines, and those both branches of an `if` define. A
loop may run no iteration, so it defines none. -/
def mustWrite (sl : Slots) : Stmt → List Place
  | .assign p _ => if sl.isSlot p then sl.defines p else []
  | .ifElse _ a b => (mustWriteBlock sl a []).filter (mustWriteBlock sl b []).contains
  | _ => []

/-- The slots that the block `b` assigns on every path to its end, or in
the slots `after` that every path reaches when it leaves `b`. -/
def mustWriteBlock (sl : Slots) : List Stmt → List Place → List Place
  | [], after => after
  | .ret _ :: _, _ => []
  | s :: rest, after => union (mustWrite sl s) (mustWriteBlock sl rest after)
end

/-- The defined proper parts that stay in their variable at the statement
`s`: those whose value, when nothing uses it, is not replaced on every path
after the statement, and whose variable is live after it. Destroying such a
part would leave its variable partly built while it still holds other
values. -/
def retained (sl : Slots) (mustWrite after : List Place) : Stmt → List Place
  | s => (defs sl s).filter fun q =>
    !(splitPlace q).2.isEmpty && !mustWrite.contains q &&
      after.any fun a => belowPlace a q

/-- Whether a value of type `t` is dropped: one of struct type, or a list
or an array of them. -/
def needsDrop : Ty → Bool
  | .struct _ => true
  | .list t | .array t _ => needsDrop t
  | _ => false

/-- The places among `ps` that no other one holds: those left when a set of
slots die together, since destroying an outer value destroys the parts it
holds already. -/
def outerOnly (ps : List Place) : List Place :=
  ps.filter fun q => !(ps.any fun p => belowPlace p q)

/-- Pruning an empty set of slots changes nothing. -/
@[simp] theorem outerOnly_nil : outerOnly [] = [] := rfl

/-- A place outside a set of places is outside the places its members hold
of each other too. -/
theorem not_mem_outerOnly {q : Place} {ps : List Place} (h : q ∉ ps) : q ∉ outerOnly ps :=
  fun hm => h (List.mem_filter.mp hm).1

/-- A filtered list whose members are all one variable has no member below
another, so pruning it changes nothing. -/
theorem outerOnly_filter_var (x : Name) (l after : List Place) :
    outerOnly (l.filter fun p => (p == .var x) && !after.contains p) =
      l.filter fun p => (p == .var x) && !after.contains p := by
  unfold outerOnly
  apply List.filter_eq_self.mpr
  intro q hq
  rw [Bool.not_eq_true', List.any_eq_false]
  intro p hp below
  rw [List.mem_filter] at hq hp
  have hq' : q = .var x := (Place.beq_iff _ _).mp (Bool.and_eq_true_iff.mp hq.2).1
  have hp' : p = .var x := (Place.beq_iff _ _).mp (Bool.and_eq_true_iff.mp hp.2).1
  subst hq' hp'
  simp [belowPlace] at below

/-- A filtered list whose members are all one variable has no member below
another, so pruning it changes nothing, with the membership test written as
a decision. -/
theorem outerOnly_filter_var_mem (x : Name) (l after : List Place) [LawfulBEq Place] :
    outerOnly (l.filter fun p => (p == .var x) && !decide (p ∈ after)) =
      l.filter fun p => (p == .var x) && !decide (p ∈ after) := by
  unfold outerOnly
  apply List.filter_eq_self.mpr
  intro q hq
  rw [Bool.not_eq_true', List.any_eq_false]
  intro p hp below
  rw [List.mem_filter] at hq hp
  have hq' : q = .var x := (Place.beq_iff _ _).mp (Bool.and_eq_true_iff.mp hq.2).1
  have hp' : p = .var x := (Place.beq_iff _ _).mp (Bool.and_eq_true_iff.mp hp.2).1
  subst hq' hp'
  simp [belowPlace_self] at below

/-- Pruning a list filtered out of a single place changes nothing. -/
theorem outerOnly_filter_singleton (x : Name) (p : Place → Bool) :
    outerOnly ([Place.var x].filter p) = [Place.var x].filter p := by
  by_cases hb : p (.var x) = true
  · rw [show [Place.var x].filter p = [Place.var x] by simp [hb]]
    unfold outerOnly
    rw [List.filter_eq_self]
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    rw [Bool.not_eq_true', List.any_eq_false]
    intro b hb' below
    rw [List.mem_singleton] at hb'
    subst hb'
    simp [belowPlace_self] at below
  · rw [show [Place.var x].filter p = [] by simp [hb], outerOnly_nil]

/-- A place among the places no other one holds is among the places. -/
theorem mem_of_mem_outerOnly {q : Place} {ps : List Place} (h : q ∈ outerOnly ps) : q ∈ ps :=
  (List.mem_filter.mp h).1

/-- The statements that drop the slots of `d`, in the order of `owned`, the
slots a function owns, in the order they die when several die at once. A
slot that the function does not own, such as a borrowed parameter, is never
dropped. A slot below another one that dies at the same point is no slot of
its own there: destroying the outer value destroys it already. The slots
selected by `ifPresent` might be empty on this path. -/
def drops (owned d : List Place) (ifPresent : Place → Bool := fun _ => false) : List Stmt :=
  (outerOnly (owned.filter (d.contains ·))).map fun p =>
    if ifPresent p then .dropIfPresent p else .drop p

/-- The slots of the parameters among `params` whose convention is among
`convs` and whose values are dropped. -/
def paramSlots (convs : List Conv) (params : List Param) : List Place :=
  (params.filter fun prm => convs.contains prm.conv && needsDrop prm.ty).map (.var ·.name)

/-- The assigned parts among `parts` of the parameters among `params` whose
convention is among `convs`. -/
def paramParts (convs : List Conv) (params : List Param) (parts : List Place) : List Place :=
  parts.filter fun q => params.any fun prm =>
    convs.contains prm.conv && prm.name == (splitPlace q).1

mutual
/-- The local variables whose values are dropped that the statement `s`
declares, in order, each once. The typed discard `_: T = e` declares
none (#401). -/
def declared : Stmt → List Place
  | .decl x t _ => if x != "_" && (needsDrop t || isTempName x) then [.var x] else []
  | .ifElse _ a b => union (declaredBlock a) (declaredBlock b)
  | .whileLoop _ body => declaredBlock body
  | _ => []

/-- The local variables whose values are dropped that the block `b`
declares, in order, each once. -/
def declaredBlock : List Stmt → List Place
  | [] => []
  | s :: rest => union (declared s) (declaredBlock rest)
end

end MojoGrimoire.Elab
