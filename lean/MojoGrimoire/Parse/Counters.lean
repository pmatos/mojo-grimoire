import MojoGrimoire.Parse.StaticTuples
import MojoGrimoire.Parse.Deques

/-!
Making a counter (#2061) from its keys, one by one or in a list, and the
values of the library that inference makes before those that others declare.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The counter of the type `t`, of keys of the type `k`, that `n` arguments
make: a list of keys, or the keys themselves. -/
def counterOf (prog : Program) (env : TyEnv) (t k : Ty) (n : Nat) (typed : List Ty → List TypedArg) : Expr × Option Ty :=
  let made (m : Name) (e : Expr) : Expr × Option Ty := (.call (methodCallee (typeName t) m) [e], some t)
  if n == 0 then (.call (typeName t) [], some t) else
  let list := match typed [.list k] with
    | [(e, some (.list u))] => if u == k then some e else none
    | _ => none
  if let some e := list then made "$ofList" (borrowedTransfer e) else
  let rs := typed (List.replicate n k)
  match rs.mapM (argumentFor prog env k) with
  | some es => (.call (methodCallee (appliedName "CounterLiteral" [Print.tyText (.array k n)]) "$of")
      (es.map borrowedTransfer), some t)
  | none =>
    if rs.any (·.2.isNone) then (.list t (rs.map (·.1)), some t)
    else (.call (noMatchName (methodCallee (typeName t) "__init__")) (rs.map (borrowedTransfer ·.1)), some t)

/-- `Counter(x, y)`, whose first argument gives the type of the keys: its own,
or that of the elements of a list, and the calls that `sequenceCall?` reads. -/
def counterCall? (prog : Program) (env : TyEnv) (f : Name) (n : Nat) (typed : List Ty → List TypedArg) :
    Option (Expr × Option Ty) := do
  if let some r := sequenceCall? prog env f n typed then return r
  guard (f == counterCall)
  let (e, u) ← (typed []).head?
  let k ← match u with
    | some (.list k) => if n == 1 then some k else materialized e u
    | u => materialized e u
  guard (keyTy prog k)
  pure (counterOf prog env (.struct (appliedName "Counter" [Print.tyText k])) k n typed)

/-- What the construction of a static tuple, a counter, a deque or a linked list of the type `t` with
`n` arguments makes. -/
def libraryCreation? (prog : Program) (env : TyEnv) (t : Ty) (n : Nat) (typed : List Ty → List TypedArg) :
    Option (Expr × Option Ty) :=
  staticCreation? prog env t n typed <|> (counterKey? prog t).map (counterOf prog env t · n typed) <|>
    (sequenceType? prog t).map (sequenceOf prog env t · n typed)

end MojoGrimoire.Parse
