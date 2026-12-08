import MojoGrimoire.Check.State

/-!
The uses, moves and liveness that ASAP elaboration needs.

Mojo destroys each value as soon as possible: right after its last use.
Elaboration finds those points with a liveness analysis that runs backwards
through each block. The unit it tracks is a slot: a variable, except in a
`__deinit__`, where each field of `self` is a slot of its own, since Mojo
destroys the fields of a value being destroyed one by one, each after its
own last use. A reference bound with `ref` is no slot: a use of it is a use
of every slot it may point into, while binding it is not a use of a bare or
field place it only locates, so an unused binding keeps nothing alive. A
subscript or `q^` on the way is read, as the compiler reads it. A `mut`
parameter is live at every exit, since the caller reads it (#251).

The checker forbids a declaration that hides a variable in scope, so a name
denotes one variable within its lexical scope. The slots that die after a
simple statement follow from the slots it uses, moves and defines (`dying`).
Elaboration drops struct values, lists and arrays of them (`needsDrop`),
and hidden slots that must live as long as a reference into them.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The slots of a function: `fieldwise` is `some fs` in a `__deinit__`,
where the fields `fs` of `self` are slots of their own, and `none`
elsewhere. `aliases` maps each reference bound with `ref` to the slots it
may point into, and `binds` to the places themselves, with each reference
among them replaced by the places it may point into. `kept` holds the `mut`
parameters, `self` among them, whose values are dropped: the caller reads
them once the function returns, so they are live at every exit (#251). -/
structure Slots where
  fieldwise : Option (List Name)
  aliases : List (Name × List Place)
  binds : List (Name × List Place)
  kept : List Place

/-- The slots that a use of the place `p` touches: the slot of its variable,
or, for `self` in a `__deinit__`, the slot of the field of `self` it is in,
or every field's slot for `self` itself. A use through a reference touches
every slot it may point into, so that they live as long as it is used. -/
def Slots.of (sl : Slots) (p : Place) : List Place :=
  match sl.aliases.lookup (splitPlace p).1 with
  | some os => os
  | none =>
    match sl.fieldwise, splitPlace p with
    | some fs, ("self", []) => fs.map (.field (.var "self") ·)
    | some _, ("self", f :: _) => [.field (.var "self") f]
    | _, (x, _) => [.var x]

/-- Whether the place `p` is a whole slot, so that transferring it or
assigning to it moves or defines the slot. A reference is not a slot:
assigning to it writes through it. -/
def Slots.isSlot (sl : Slots) (p : Place) : Bool :=
  if (sl.aliases.lookup (splitPlace p).1).isSome then false else
  match sl.fieldwise, p with
  | some _, .var "self" => false
  | some _, .field (.var "self") _ => true
  | _, .var _ => true
  | _, _ => false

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
    let targets := if sl.isSlot p != partsOnly then sl.of p else []
    union targets (indexMoves sl p partsOnly)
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
to a whole slot. -/
def defs (sl : Slots) : Stmt → List Place
  | .decl x _ (some _) => [.var x]
  | .assign p _ => if sl.isSlot p then [p] else []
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
    if sl.isSlot p then uses sl e else union (uses sl e) (union (sl.of p) (indexUses sl p))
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

/-- The slots that die right after the simple statement `s`, given the
slots `gone` that its expressions destroy or consume, and the slots `after`
live after it: those it uses but neither moves away nor leaves in `gone`,
and those it defines, unless they are live. `gone` holds values that die
before `s` defines anything, so it never holds the value that `s` defines,
even when an assignment destroys or consumes the old value of the slot it
assigns. -/
def dying (sl : Slots) (s : Stmt) (gone after : List Place) : List Place :=
  diff (union (diff (usesStmt sl s) (union (movesStmt sl s) gone)) (defs sl s)) after

/-- Whether a value of type `t` is dropped: one of struct type, or a list
or an array of them. -/
def needsDrop : Ty → Bool
  | .struct _ => true
  | .list t | .array t _ => needsDrop t
  | _ => false

/-- The statements that drop the slots of `d`, in the order of `owned`, the
slots a function owns, in the order they die when several die at once. A
slot that the function does not own, such as a borrowed parameter, is never
dropped. The slots selected by `ifPresent` might be empty on this path. -/
def drops (owned d : List Place) (ifPresent : Place → Bool := fun _ => false) : List Stmt :=
  (owned.filter (d.contains ·)).map fun p => if ifPresent p then .dropIfPresent p else .drop p

/-- The slots of the parameters among `params` whose convention is among
`convs` and whose values are dropped. -/
def paramSlots (convs : List Conv) (params : List Param) : List Place :=
  (params.filter fun prm => convs.contains prm.conv && needsDrop prm.ty).map (.var ·.name)

mutual
/-- The local variables whose values are dropped that the statement `s`
declares, in order, each once. -/
def declared : Stmt → List Place
  | .decl x t _ => if needsDrop t || isTempName x then [.var x] else []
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
