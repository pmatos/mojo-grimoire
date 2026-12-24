import MojoGrimoire.Comptime.Expression

/-!
Operators whose method has parameters in brackets, in a program with
compile-time code (#2047). `a + b` is the call of `a.__add__(b)` or of
`b.__radd__(a)`: when a declaration of one of the two has parameters, the
pass chooses the declaration that fits best, and calls the instance that the
operands give. A method without parameters is left to the choice that every
program makes (`MojoGrimoire.Parse.chooseBinary`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether some method of the program named `m`, or an initializer, has
parameters in brackets. -/
def isOpenMethod (m : Name) : M Bool := do
  let p := (← get).source
  let ends (key : Name) := ((key.splitOn "#").headD "").endsWith ("." ++ m)
  pure (p.signatures.any (ends ·.1) || p.generics.any (ends ·.1))

/-- The method `m` of the struct `x` of the program that an operator with the
operands `args` runs, the receiver first: its name there, or the callee that
stands for the error of none or of more than one that fits (`chosenRival`).
`call` is the text of the operator. `none` when the struct declares no `m`. An
operator that stores in its left operand is resolved whether or not that may
change, which is an error of its own (`inPlace`). -/
def operatorChoice (r : Reader) (sc : Scope) (x m call : Name) (args : List Expr) (inPlace : Bool := false) :
    M (Option (Except Name Name)) := do
  let some (s, _) := (← get).structs.lookup x | pure none
  let some sd ← sourceStruct? s | pure none
  let p := (← get).source
  let all := (sd.methods.zipIdx.filter fun (fd, _) => fd.name == m).zipIdx.map fun ((fd, i), k) =>
    let params := (withSelf s fd).params.map fun a => if inPlace && a.name == "self" then { a with conv := .read } else a
    (({ index := k, key := s ++ "." ++ overloadName m k, params
        sig := (signature? p (signatureKey (some s) m k)).getD {} } : Rival), i)
  if all.isEmpty then return none
  let names := (← envOf s).names ++ [("Self", Meaning.type (.struct x))]
  let bind (c : Rival) : M (List (Name × Meaning)) := do
    let given ← match filledBy p c.key c.params args with
      | .ok given => pure given
      | .error why => reject sc (misfit m c.params.length args.length why)
    bindParams r sc m c.sig names [] fun f => inferFrom sc given f >>= inferDefaults r c.key c.params names args
  match ← chosenRival r sc m call (all.map (·.1)) names args bind with
  | .error f => pure (some (.error f))
  | .ok c =>
    if c.sig == {} then
      callMethod r (some x) m
      return some (.ok m)
    let some (_, i) := all.find? (·.1.index == c.index) | pure none
    pure (some (.ok (← requestMethod r x i (← bind c))))

/-- The operator call of no declaration of the method `m` of the struct `x`:
the misfit of the only one, or that none of several fits, or more than one
does, as the callee `f` tells. -/
def operatorMisfit (r : Reader) (sc : Scope) (x m call f : Name) (args : List Expr) : M Expr := do
  let other : Expr := .call (methodCallee x (if isAmbiguousName f then f else operatorNoMatch m)) args
  let some (s, _) := (← get).structs.lookup x | pure other
  let some sd ← sourceStruct? s | pure other
  if sd.methods.countP (·.name == m) != 1 then return other
  caught (do pure (.call (methodCallee x (← methodOpen r sc x m call none [] (args.drop 1))) args)) (erroneous sc)

/-- The call that `a op b` with the text `call` is, when one of the methods that
it may call has parameters in brackets: of the left operand's method if it fits,
and else of the right operand's reflected one. A copy of a body keeps the
direction that the check of the declaration found. -/
def operatorStep (r : Reader) (sc : Scope) (op : BinOp) (call : Name) (a b : Expr) : M (Option Expr) := do
  let (m, back) := (binaryMethod op, reflectedMethod op)
  if op == .and || op == .or then return none
  unless (← isOpenMethod m) || (← isOpenMethod back) do return none
  let st ← get
  let turned := !st.checking && st.chosen.any (·.1 == s!"{st.current} ~{call}")
  let on (e : Expr) : M (Option Name) := return match ← typeOf sc e with
    | some (.struct x) => some x
    | _ => none
  let left ← on a
  let forward ← match left, turned with
    | some x, false => operatorChoice r sc x m call [a, b]
    | _, _ => pure none
  if let some (.ok m') := forward then
    return if m' == m then none else left.map fun x => .call (methodCallee x m') [a, b]
  if let some y ← on b then
    if let some (.ok m') ← operatorChoice r sc y back ("~" ++ call) [b, a] then
      return if m' == back then none else some (.call (methodCallee y m' true) [a, b])
  match left, forward with
  | some x, some (.error f) => some <$> operatorMisfit r sc x m call f [a, b]
  | _, _ => pure none

/-- The call that `p op= e` with the text `call` is, when the in-place method of
the value of `p` has parameters in brackets. -/
def inPlaceStep (r : Reader) (sc : Scope) (f call : Name) (p : Place) (e : Expr) : M (Option Expr) := do
  let some (_, op) := augOps.find? (·.1 == f) | return none
  let m := inPlaceMethod op
  if !(← isOpenMethod m) then return none
  let target ← r.expr sc (.place p)
  let args := [target, ← r.expr sc e]
  let some (.struct x) ← typeOf sc target | return some (.call f args)
  match ← operatorChoice r sc x m call args true with
  | some (.ok m') => pure (some (.call (if m' == m then f else methodCallee x m') args))
  | some (.error f) => some <$> operatorMisfit r sc x m call f args
  | none => pure (some (.call f args))

end MojoGrimoire.Comptime
