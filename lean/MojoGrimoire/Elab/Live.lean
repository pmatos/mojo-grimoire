import MojoGrimoire.Elab.LoopWrites
import MojoGrimoire.Check.Places
import MojoGrimoire.Check.Reach
import MojoGrimoire.Elab.Slots
import MojoGrimoire.Elab.PointerSlots

/-!
The uses, moves and liveness that ASAP elaboration needs.

Mojo destroys each value as soon as possible: right after its last use.
Elaboration finds those points with a liveness analysis that runs backwards
through each block. The unit it tracks is a slot (`MojoGrimoire.Elab.Slots`):
a variable, a field of a value that dies field by field, or a part that
the body assigns. A reference bound with `ref` is no slot: binding it is
not a use of a bare or field place it only locates, so an unused binding
keeps nothing alive. A
subscript or `q^` on the way is read, as the compiler reads it. A `mut`
parameter is live at every exit, since the caller reads it (#251), and so
is a field of one that the body assigns.

The checker forbids a declaration that hides a variable in scope, and the
parser gives one that shadows a variable of an enclosing block a name of
its own (`MojoGrimoire.Parse.unshadow`), so a name denotes one variable
within its lexical scope. The slots that die after a
simple statement follow from the slots it uses, moves and defines (`dying`).
Elaboration drops the values of every type whose end counts (`needsDrop`),
numbers, texts and lists included, since the memory that they lie in ends
with them (#1592), and hidden slots that must live as long as a reference into them.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The slots of `a` that are not in `b`. -/
def diff (a b : List Place) : List Place := a.filter (!b.contains ·)

/-- The slots that a call of the method `m` reads of its receiver `p`: one that gives another pointer from a pointer to
any origin, such as `p.unsafe_offset(1)`, only looks at it. -/
def Slots.received (sl : Slots) (p : Place) (m : Name) : List Place :=
  if pointerOnly m && !pointeeMethod m then sl.named p else sl.of p

/-- Whether the method `m` of `p` only looks at a pointer to any origin, and at those among its arguments, as a
comparison does. -/
def Slots.looksWith (sl : Slots) (p : Place) (m : Name) : Bool :=
  sl.looksAt p && pointerOnly m && !pointeeMethod m

/-- The slots that a call given the value of `e` uses besides those that `e` does: all that a pointer to any origin
may point to, where `e` only looks at one, or those its type names (`Slots.written`). -/
def Slots.passed (sl : Slots) (e : Expr) : List Place :=
  let given := fun (p : Place) => if sl.looksAt p then sl.of p else []
  match e with
  | .place p | .transfer p => given p
  | .method p m _ => if movesPointer m then given p else []
  | .temp x _ => given (.var x)
  | e => sl.written e

mutual
/-- The slots that the index expressions of the place `p` use. -/
def indexUses (sl : Slots) : Place → List Place
  | .var _ => []
  | .field p _ => indexUses sl p
  | .index p i => union (indexUses sl p) (diff (uses sl i) (tempsIn i))
  | .transferred p => indexUses sl p
  | .deref _ e => uses sl e

/-- The slots that the expression `e` uses. A place uses its own slot and
those its index expressions use; a temporary its hidden variable too. The
right operand of `and` or `or` uses nothing when a literal on the left skips
it (`shortCircuit`). -/
def uses (sl : Slots) : Expr → List Place
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []
  | .place p | .transfer p => union (sl.named p) (indexUses sl p)
  | .copy p => union (sl.of p) (indexUses sl p)
  | .call _ args => usesList sl args
  | .method p m args =>
    union (if receiverEvaluated p m then union (sl.received p m) (indexUses sl p) else [])
      (if sl.looksWith p m then namedList sl args else usesList sl args)
  | .unary _ a => uses sl a
  | .binary op a b => if shortCircuit op a then [] else union (uses sl a) (uses sl b)
  | .list _ es | .listInit _ es => usesList sl es
  | .withDrops e _ _ _ => uses sl e
  | .temp x e => union (sl.named (.var x)) (uses sl e)
  | .callValue _ c args => union (uses sl c) (usesList sl args)

/-- The slots that the expressions `es` use, given to a call or to a value that holds them. -/
def usesList (sl : Slots) : List Expr → List Place
  | [] => []
  | e :: es => union (union (uses sl e) (sl.passed e)) (usesList sl es)

/-- The slots that the expressions `es` use, given to an operation that only looks at pointers to any origin. -/
def namedList (sl : Slots) : List Expr → List Place
  | [] => []
  | e :: es => union (uses sl e) (namedList sl es)
end

/-- The slots that `_ = e` uses (`Slots.discarded`). -/
def discardUses (sl : Slots) : Expr → List Place
  | .place (.var x) => sl.discarded (.var x)
  | e => uses sl e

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
  | .place p => if splitPlace.indexed p || throughTransfer p then uses sl (.place p) else indexUses sl p
  | e => uses sl e

/-- The exact target of a reference binding, before resolving aliases:
a variable or a path of fields, also when borrowed with a final `^`.
The binding reads `p^` as a whole (`bindUses`), but a later use of
`r.f` through `ref r = p^` reads only `p.f` (#102). -/
def directTarget (p : Place) : Option Place :=
  let q := slotPlace p
  if p == q || p == .transferred q then some q else none

mutual
/-- The whole-slot or proper-part transfers in indices of `p` (see `moves`). -/
def indexMoves (sl : Slots) (p : Place) (partsOnly := false) : List Place :=
  match p with
  | .var _ => []
  | .field p _ => indexMoves sl p partsOnly
  | .index p i => union (indexMoves sl p partsOnly) (moves sl i partsOnly)
  | .transferred p => indexMoves sl p partsOnly
  | .deref _ e => moves sl e partsOnly

/-- The slots that the expression `e` moves away whole, with `p^` of a
whole slot. With `partsOnly`, it reports the slots of transferred proper
parts: after such a move the slot may hold no value to destroy. -/
def moves (sl : Slots) (e : Expr) (partsOnly := false) : List Place :=
  match e with
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []
  | .transfer p =>
    union (transferSlots sl p partsOnly) (indexMoves sl p partsOnly)
  | .place p | .copy p => indexMoves sl p partsOnly
  | .call _ args => movesList sl args partsOnly
  | .method p _ args => union (indexMoves sl p partsOnly) (movesList sl args partsOnly)
  | .unary _ a => moves sl a partsOnly
  | .binary op a b =>
    if shortCircuit op a then [] else union (moves sl a partsOnly) (moves sl b partsOnly)
  | .list _ es | .listInit _ es => movesList sl es partsOnly
  | .withDrops e _ _ _ | .temp _ e => moves sl e partsOnly
  | .callValue _ c args => union (moves sl c partsOnly) (movesList sl args partsOnly)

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

/-- The slots that the declaration of a variable of type `t` uses: those of its
value, and what the pointers in it may point to (`Slots.pointed`). With no value, the places that
the type names are not used. -/
def declUses (sl : Slots) (t : Ty) (init : Option Expr) : List Place :=
  if init.isNone then [] else union (usesOpt sl init) (sl.pointed t)

/-- The slots that `return` with the optional value `value` uses: those of
the value, but in a function that returns a reference, where `return x`
of a variable only locates it, so that `x` dies at its last use before,
or where the function starts when it has none (#1186). -/
def retUses (sl : Slots) (value : Option Expr) : List Place :=
  if sl.refResult && value matches some (.place (.var _)) then [] else usesOpt sl value

/-- The slots defined by a declaration with an initial value or an assignment
to a slot: the slot and the assigned parts below it. -/
def defs (sl : Slots) : Stmt → List Place
  | .decl x _ (some _) => .var x :: sl.partsUnder x
  | .assign p _ => if sl.isSlot p then sl.defines p else []
  | _ => []

/-- Whether locating the place `p` reads a value: through an element, whose
subscript reads the list, array or `Int` it indexes, or through `q^`, which
borrows `q`, or through a call. A bare variable or a field of one is only located. -/
def locatedReads : Place → Bool := MojoGrimoire.Check.evaluatedReceiver

/-- The slots that a place on a line of its own uses (`locatedReads`): the
slots its index expressions use, and the value it reads where locating it
reads one. -/
def locatedUses (sl : Slots) (p : Place) : List Place :=
  union (if locatedReads p then sl.of p else []) (indexUses sl p)

/-- The slots that the simple statement `s` uses. An assignment uses what its value's type
names (`written`), one to a part of a slot the slot. A `ref` binding uses only what its expression
evaluates, not the place it binds (`bindUses`). A place on a line of its
own uses only what locating it reads (`locatedUses`). -/
def usesStmt (sl : Slots) : Stmt → List Place
  | .decl _ t init => declUses sl t init
  | .refDecl _ e => bindUses sl e
  | .assign p e =>
    if sl.isSlot p then union (uses sl e) (union (sl.above p) (sl.written e))
    else union (uses sl e) (union (sl.named p) (indexUses sl p))
  | .expr (.place p) => locatedUses sl p
  | .expr e => uses sl e
  | .discard e => discardUses sl e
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
slots an assignment defines, those both branches of an `if` define, or its
first one alone when the condition is `True`, and those
that either block of a `finally`, or the protected body of a `try`, defines:
an error before the assignment keeps alive what it needs (`edgeBlock`). A
loop may run no iteration, so it defines none, but a `while True` runs its first (`loopWrites`),
and a `case` that fails leaves it to the next ones (`caseWrites`). -/
def mustWrite (sl : Slots) : Stmt → List Place
  | .assign p _ => if sl.isSlot p then sl.defines p else []
  | .ifElse c a b =>
    let yes := mustWriteBlock sl a []
    if c == .call "$try" [] || c == .bool true then yes
    else if c == .call "$finally" [] || c == .call "$success" [] || c == .call "$leaving" [] then
      union yes (mustWriteBlock sl b [])
    else if c == casesHead then caseWrites (fun p => if sl.isSlot p then sl.defines p else []) a b
    else yes.filter (mustWriteBlock sl b []).contains
  | .whileLoop c a => if c == .bool true then loopWrites (fun p => if sl.isSlot p then sl.defines p else []) a else []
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

/-- Whether a value of type `t` is dropped. The end of a number, a text, a
list or a function prints nothing, but a pointer to it is dead from there on.
A list of pointers, or what a loop takes from one, keeps what they point to
alive instead (`Slots.pointed`).
A range has no end that a program can see. Its private loop copy stays
available across a handler (#239). -/
def needsDrop : Ty → Bool
  | t@(.struct _) => (rangeType? t).isNone
  | .array t _ => needsDrop t
  | .list t | .listIter t .consuming => !onlyPointers t
  | .num _ | .bool | .string | .fn .. => true
  | _ => false

/-- Whether an operation builds its result of type `t` in the place it is
assigned to. A number, a `Bool` and a function are handed over and then
stored. -/
def builtInPlace : Ty → Bool
  | .num _ | .bool | .fn .. => false
  | t => needsDrop t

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

/-- `outerOnly_filter_var` with the membership test written as a decision. -/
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

mutual
/-- The names that the statement `s` declares, before those in `acc`. -/
def declaredNames (acc : List Name) : Stmt → List Name
  | .decl x _ _ => x :: acc
  | .ifElse _ a b => declaredNamesBlock (declaredNamesBlock acc b) a
  | .whileLoop _ body => declaredNamesBlock acc body
  | _ => acc

/-- The names that the block `b` declares, before those in `acc`. -/
def declaredNamesBlock (acc : List Name) : List Stmt → List Name
  | [] => acc
  | s :: rest => declaredNames (declaredNamesBlock acc rest) s
end

/-- The names that the block `b` declares more than once. -/
def declaredAgain (b : List Stmt) : List Name := again (declaredNamesBlock [] b)
where
  again : List Name → List Name
    | [] => []
    | x :: xs => if xs.contains x then x :: again xs else again xs

end MojoGrimoire.Elab
