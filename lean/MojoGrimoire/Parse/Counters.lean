import MojoGrimoire.Parse.StaticTuples
import MojoGrimoire.Parse.Deques

/-!
Making a counter (#2061) from its keys, one by one or in a list, and the
values of the library that inference makes before those that others declare.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The list of what a loop over the inferred value `r` gives, and the type of each
of these: a list itself, the keys of a dictionary or a counter, and the elements
of an array, a set, a deque, a linked list or a range. -/
def iteratedList? (prog : Program) (r : TypedArg) : Option (Expr × Ty) := do
  let t ← r.2
  let listed (u : Ty) := some (.call (functionName "listOf" [Print.tyText t, Print.tyText u]) [borrowedTransfer r.1], u)
  if let some range := rangeType? t then return (.listInit range.elem [borrowedTransfer r.1], range.elem)
  match t with
  | .list u => some (r.1, u)
  | .array u _ => listed u
  | .struct s =>
    let sd ← findStruct prog s
    guard (isDictTy t || isSetTy t || isCounterTy t || isSequenceTy t)
    let .list u ← sd.fields.lookup entriesField | none
    if isDictTy t || isCounterTy t then listed (← (fieldOf prog u "key").toOption) else listed u
  | _ => none

/-- The type of the keys of the counters of the type `t`, if the program
declares it. -/
def counterKey? (prog : Program) (t : Ty) : Option Ty := do
  guard (isCounterTy t)
  let .list (.struct entry) ← (findStruct prog (typeName t)).bind (·.fields.lookup entriesField) | none
  (← findStruct prog entry).fields.lookup "key"

/-- The counter of the type `t`, of keys of the type `k`, that `n` arguments
make: a list of keys, or the keys themselves. -/
def counterOf (prog : Program) (env : TyEnv) (t k : Ty) (n : Nat) (typed : List Ty → List TypedArg) : Expr × Option Ty :=
  let made (m : Name) (e : Expr) : Expr × Option Ty := (.call (methodCallee (typeName t) m) [e], some t)
  if n == 0 then (.call (typeName t) [], some t) else
  let list := match typed [] with
    | [r] => (iteratedList? prog r).bind fun (e, u) => if u == k then some e else none
    | _ => none
  if let some e := list then made "$ofList" (borrowedTransfer e) else
  -- The type of a literal may be declared only before the next round.
  if n == 1 && (typed []).any (·.2.any (undeclaredIn prog)) then (.list t ((typed []).map (·.1)), some t) else
  let rs := typed (List.replicate n k)
  match rs.mapM (argumentFor prog env k) with
  | some es =>
    -- Each key is a copy, which a list of keys has only where it asks for one.
    let copied (e : Expr) : Bool := match e with
      | .place (.transferred _) => false
      | e => e matches .place _
    if copyingOf prog k == .explicit && es.any copied then
      made "$ofList" (.call (functionName "listOf" [Print.tyText (.array k n), Print.tyText k]) [.list (.array k n) es])
    else (.call (methodCallee (appliedName "CounterLiteral" (Print.tyText (.array k n) :: (tableBuilders prog t).map Print.tyText)) "$of")
      (es.map borrowedTransfer), some t)
  | none =>
    if rs.any (·.2.isNone) then (.list t (rs.map (·.1)), some t)
    else (.call (noMatchName (methodCallee (typeName t) "__init__")) (rs.map (borrowedTransfer ·.1)), some t)

/-- `Counter(x, y)`, whose first argument gives the type of the keys: its own,
or that of the elements of a list, and the calls that `sequenceCall?` reads. -/
def counterCall? (prog : Program) (env : TyEnv) (f : Name) (n : Nat) (typed : List Ty → List TypedArg) :
    Option (Expr × Option Ty) := do
  if let some r := sequenceCall? prog env f n typed then return r
  if f == asIndexCall then
    let [(e, u)] := typed [] | none
    let some u := u | return (.call f [e], some .int)
    -- A number with a point is a `Float64` first, which `Int(1.5)` does not make of it.
    let (e, u) := if e matches .num (.literal _) then numberConversion prog (.float .float64) e (some u) else (e, some u)
    return if u.any (conformsTo prog · "Intable") then numberConversion prog (.int .int) e u else (.list (.list (literalTy 0)) [], some .int)
  guard (f == counterCall)
  let (e, u) ← (typed []).head?
  let k ← match u with
    | some t => if n == 1 then (iteratedList? prog (e, some t)).map (·.2) <|> materialized e u else materialized e u
    | none => none
  guard (keyTy prog k)
  pure (counterOf prog env (.struct (appliedName "Counter" [Print.tyText k])) k n typed)

/-- What the construction of a static tuple, a counter, a deque, a linked list or a set of small numbers of the type `t` with
`n` arguments makes. -/
def libraryCreation? (prog : Program) (env : TyEnv) (t : Ty) (n : Nat) (typed : List Ty → List TypedArg) :
    Option (Expr × Option Ty) :=
  staticCreation? prog env t n typed <|> (counterKey? prog t).map (counterOf prog env t · n typed) <|>
    (sequenceType? prog t).map (sequenceOf prog env t · n typed) <|> do
      guard (isBitSetTy t && n != 0)
      let es := typed []
      pure ((bitSetOf? (some t) es).getD
        (.call (noMatchName (methodCallee (typeName t) "__init__")) (es.map (borrowedTransfer ·.1)), some t))

end MojoGrimoire.Parse
