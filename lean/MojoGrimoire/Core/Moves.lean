import MojoGrimoire.Core.Syntax

/-!
Moves at a last use, as elaboration writes them (#1594).

A copy that is the last use of a variable, or of a field that is assigned
again before it is read, is a move. Elaboration marks each one, with a pattern
of drops that nothing else writes: a value that moves where a copy would go
(`movedOf`, `movedApart`), or that stays where it is (`silentOf`), a receiver that moves into the call's `self`
(`takenReceiver`), and a copy right after which its source dies
(`dyingAfter`).
-/

namespace MojoGrimoire.Core

/-- Whether the place `p` is a variable or a field of one, at any depth. -/
def Place.isPath : Place → Bool
  | .var _ => true
  | .field p _ => p.isPath
  | _ => false

/-- Whether `p` and `q` are one variable, or one field of it. -/
def Place.samePath : Place → Place → Bool
  | .var x, .var y => x == y
  | .field p f, .field q g => f == g && p.samePath q
  | _, _ => false

theorem samePath_self {p : Place} (h : p.isPath) : p.samePath p := by
  match p with
  | .var _ => simp [Place.samePath]
  | .field p _ => simpa [Place.samePath] using samePath_self (by simpa [Place.isPath] using h)

/-- The variable or field `p` moved out at its last use, which only
elaboration writes: the value of `p`, with `p` dying as it is read, which the
destination takes instead of a copy (#1594). -/
def movedOf (p : Place) : Expr := .withDrops (.place p) [p] [] []

/-- The variable or field that `e` moves out at its last use (`movedOf`). -/
def Expr.moved? : Expr → Option Place
  | .withDrops (.place p) [q] [] [] => if p.samePath q then some p else none
  | _ => none

/-- The variable or field `p` moved out at its last use, where another operand
of the operation still reads another part of the same variable: only
elaboration writes it. The value moves into a temporary first, in the turn that
a copy of `p` would have (#1594). -/
def movedApart (p : Place) : Expr := .withDrops (movedOf p) [] [] []

/-- The variable or field that `e` moves out into a temporary (`movedApart`). -/
def Expr.movedApart? : Expr → Option Place
  | .withDrops (.withDrops (.place p) [q] [] []) [] [] [] => if p.samePath q then some p else none
  | _ => none

/-- The variable or field `p` moved out at its last use into a new variable that takes the
value where it is, with no move initializer run: only elaboration writes it, for a
move that is not made (#1594). No other expression names the death of what it moves. -/
def silentOf (p : Place) : Expr := .withDrops (movedOf p) [] [p] []

/-- The variable or field that `e` gives to a new variable where it is (`silentOf`),
by itself or in `T(copy=x)`. -/
def Expr.silent? : Expr → Option Place
  | .withDrops (.withDrops (.place p) [q] [] []) [] [r] []
  | .withDrops (.call _ [.withDrops (.place p) [q] [] []]) [] [r] [] =>
    if p.samePath q && p.samePath r then some p else none
  | _ => none

/-- The value of the call `e`, which may raise, moved into the variable that takes it
(`movedIn`), or built there (`builtIn`): only elaboration writes them (#1594). -/
def movedIn (e : Expr) : Expr := .withDrops (.withDrops e [] [] []) [] [] []

@[inherit_doc movedIn]
def builtIn (e : Expr) : Expr := .withDrops (movedIn e) [] [] []

/-- Whether `e` moves the value of a call into its variable (`movedIn`). -/
def Expr.isMovedIn : Expr → Bool
  | .withDrops (.withDrops (.withDrops _ [] [] []) [] [] []) [] [] [] => false
  | .withDrops (.withDrops _ [] [] []) [] [] [] => true
  | _ => false

/-- Whether `e` builds the value of a call in its variable (`builtIn`). -/
def Expr.isBuiltIn : Expr → Bool
  | .withDrops (.withDrops (.withDrops _ [] [] []) [] [] []) [] [] [] => true
  | _ => false

theorem moved?_movedOf {p : Place} (h : p.isPath) : (movedOf p).moved? = some p := by
  simp [Expr.moved?, movedOf, samePath_self h]

/-- The operand `e`, a place or a call that returns a reference, copied in
its turn among the operands of an operation, a copy right after which `drops`
die: only elaboration writes it, where the copy is the last use of the
variables that hold what it reads. No other expression names a death twice. -/
def dyingAfter (e : Expr) (drops : List Place) : Expr :=
  .withDrops (.withDrops e [] [] drops) [] [] drops

/-- What `e` copies before the places that then die (`dyingAfter`). -/
def Expr.dyingAfter? : Expr → Option (Expr × List Place)
  | .withDrops (.withDrops e [] [] (d :: ds)) [] [] (_ :: _) => some (e, d :: ds)
  | _ => none

/-- The place `p^` at the head of the places that die once the operands of a
call of a method are read: the receiver, the variable or field `p`, does not
die but moves into the call's `self`. Only elaboration writes it, where the
call is the last use of `p`. It is `p^^` when an argument still reads
another part of the variable, so that `p` moves into a temporary first
(`movedApart`). -/
def takenReceiver (p : Place) (apart : Bool) : Place :=
  if apart then .transferred (.transferred p) else .transferred p

/-- The place that `p^` takes, and `p` itself when it takes none. -/
def Place.taken : Place → Place
  | .transferred p => p
  | p => p

/-- Whether the receiver `p` is the variable or field `q`, or the hidden
variable `q` that holds the value a call returns. -/
def Place.heldIn (p : Place) (q : Place) : Bool :=
  match p, q with
  | .deref _ (.temp y _), .var x => x == y
  | p, q => p.samePath q

/-- The variable that the call of a method `e`, which destroys the places
`pre` once its operands are read, moves into its `self` (`takenReceiver`),
the call with `x^` as its receiver, and what is left of `pre`. The receiver
may be the hidden variable that holds a value (`Place.heldIn`). -/
def Expr.takenReceiver? (e : Expr) (pre : List Place) : Option (Expr × List Place) :=
  match e, pre with
  | .method p m es, .transferred q :: ds =>
    if p.heldIn q.taken then some (.method (if q matches .transferred _ then .transferred (.transferred p) else .transferred p) m es, ds)
    else none
  | _, _ => none

/-- The expression `e`, but a variable or field moved out at its last use
(`movedOf p`, `silentOf p`) as the transfer `p^`, and a receiver that moves there
(`takenReceiver`) as one too, which they are evaluated as. -/
def Expr.asTransfer (e : Expr) : Expr :=
  match e with
  | .withDrops (.place p) [q] [] [] => if p.samePath q then .transfer p else e
  | .withDrops (.withDrops (.place p) [q] [] []) [] [r] []
  | .withDrops (.call _ [.withDrops (.place p) [q] [] []]) [] [r] [] =>
    if p.samePath q && p.samePath r then .transfer p else e
  | .withDrops op pre early post =>
    match op.takenReceiver? pre with
    | some (op, pre) => .withDrops op pre early post
    | none => e
  | e => e

end MojoGrimoire.Core
