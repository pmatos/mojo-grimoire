import MojoGrimoire.Comptime.Places
import MojoGrimoire.Comptime.PartsRead
import MojoGrimoire.Comptime.TypeOf

/-!
The augmented assignment to what a method with parameters in brackets gives (#2047), in a
program with compile-time code.

`q[i] op= e` changes the reference that the getter returns, if it returns one. A getter
that gives a value needs a setter beside it: the index is evaluated first, then `e`, then
the getter reads the value, the operator changes it, and the setter takes it.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the operand `e` may be read at any time before the statement that holds it
ends: it is a literal, a variable, a field of one or an operator on such operands. -/
def readsAnyTime : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ => true
  | .place p => p.isPath
  | .unary _ a => readsAnyTime a
  | .binary _ a b => readsAnyTime a && readsAnyTime b
  | _ => false

/-- The operands `es` with those that do something in variables of their own, and the
statements that give them their values, in order. -/
def heldOperands (what : String) (es : List Expr) : M (List Stmt × List Expr) := do
  let made ← es.mapM fun e => do
    if readsAnyTime e then return ([], e)
    let x ← freshName what
    pure ([Stmt.decl x .unknown (some e)], .place (.var x))
  pure (made.flatMap (·.1), made.map (·.2))

/-- Whether the part `part` has a setter, and whether the getter that reads it, called
`call`, returns a reference. -/
def OpenPart.kind (r : Reader) (sc : Scope) (part : OpenPart) (call : Name) : M (Bool × Bool) := do
  let (s, _) := ((← get).structs.lookup part.struct).getD (part.struct, [])
  let some sd ← instanceDecl? part.struct s | return (false, false)
  let sets := sd.methods.any (·.name == part.method true)
  let read ← partCall r sc part call
  let out := (← get).out
  let refs := match read with
    | .call f _ => (findStruct out part.struct).any fun sd =>
        sd.methods.any fun fd => methodCallee part.struct fd.name == f && fd.origin.isSome
    | _ => false
  pure (sets, refs)

/-- The statements that `p op= e` is, by the callee `f` of the operator, when a method with
parameters in brackets reads the part `p` or writes it. -/
def updateStep (r : Reader) (sc : Scope) (f : Name) (p : Place) (e : Expr) : M (Option (List Stmt)) := do
  if (← parameterPart? r sc p).isSome then return some [.expr (.call f [.place (← r.place sc p), ← r.expr sc e])]
  let part ← match ← openPart? r sc p with
    | some part => pure part
    | none => match ← openPart? r sc p true with
      | some part => pure part
      | none => return none
  let (q, args) := match p with
    | .index q i => (q, (indices? i).getD [i])
    | .field q x => (q, [.str x])
    | p => (p, [])
  let (sets, refs) ← part.kind r sc (Print.exprText 0 (.place p))
  if refs then return some [.expr (.call f [.place (← r.place sc p), ← r.expr sc e])]
  if !sets then reject sc (.immutablePlace p)
  let (before, args) ← heldOperands "index" args
  let (between, es) ← heldOperands "operand" [e]
  let x ← freshName "part"
  let body := before ++ between ++
    [.decl x .unknown (some (.method q (part.method false) args)), .expr (.call f (.place (.var x) :: es)),
      .expr (.method q (part.method true) (args ++ [.transfer (.var x)]))]
  some <$> r.block sc body

/-- The statements that `p = e` is when a method with parameters in brackets reads or writes
the part `p` and a setter takes it. The getter of the part must be there and take the index,
and the value has the type that it gives before the setter takes it
(`tests/sweep/struct-subscripts/README.md`). -/
def storeStep (r : Reader) (sc : Scope) (p : Place) (e : Expr) : M (Option (List Stmt)) := do
  let part ← match ← openPart? r sc p true with
    | some part => pure part
    | none => match ← openPart? r sc p with
      | some part => pure part
      | none => return none
  let (s, _) := ((← get).structs.lookup part.struct).getD (part.struct, [])
  let declares (m : Name) := do pure ((← instanceDecl? part.struct s).any (·.methods.any (·.name == m)))
  let (getter, setter) := (part.method false, part.method true)
  unless ← declares setter do return none
  unless ← declares getter do
    return some [.expr (← erroneous sc (.missingMethod (.struct part.struct) getter))]
  let call := Print.exprText 0 (.place p)
  -- One of several plain methods is chosen when the types are known.
  let plain (m : Name) (e : Expr) : Expr := match e with
    | .call f (_ :: args) => if f == methodCallee part.struct m then .method part.owner m args else e
    | e => e
  let read := plain getter (← partCall r sc part call)
  let got ← typeOf sc read
  if got.isNone || (← get).checking then
    if (← errorOf sc read).isSome then return some [.expr read]
  if got.isNone || got == (← typeOf sc (← r.expr sc e)) then
    return some [.expr (plain setter (← partCall r sc part call (some e)))]
  let (before, args) ← heldOperands "index" part.args
  let x ← freshName "part"
  let before ← r.block sc before
  let sc := before.foldl Scope.after sc
  let held := Stmt.decl x (got.getD .unknown) (some (← r.expr sc e))
  let set ← partCall r (sc.after held) { part with args } call (some (.transfer (.var x)))
  pure (some (before ++ [held, .expr (plain setter set)]))

end MojoGrimoire.Comptime
