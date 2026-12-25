import MojoGrimoire.Parse.FunDecl

/-!
The parsing of the cases that an `enum` or a `union` declares (#1810).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads a type that ends a value of a case or stands before its `=`, or
nothing where another expression stands. -/
def valueType? (fuel : Nat) : P (Option Ty) := do
  if (← peek) matches some (.int _) then return none
  let read : P (Ty × Bool) := do
    let t ← annotation fuel
    pure (t, (← peek).any fun k => [.sym ",", .sym ")", .sym "="].contains k)
  match read.run (← get) with
  | .ok ((t, true), st) =>
    -- What is read as the text of an expression is a value here (`expressionAsType`).
    if let .struct x := t then if isTypeExpression x then return none
    set st
    pure (some t)
  | _ => pure none

/-- Reads the `i`th value of a case, from 1: its parameter, and what the body of
the case holds for it (`makerBody`). It is a type. A name `x:` before it, a `var`
or `ref`, a default value and an expression that is no type are read too, for
their errors (`payloadError`). -/
def caseValue (fuel i : Nat) : P (Param × Expr) := do
  let mark ← if ← acceptKw "var" then pure (some varPart) else if ← acceptKw "ref" then pure (some refPart) else pure none
  let named := (← peek) matches some (.ident _) && (← peek2) == some (.sym ":")
  let x ← if named then do let x ← bindingName; expectSym ":"; pure x else pure (payloadName i)
  let held : Expr := .transfer (.var x)
  let t ← if named || mark.isSome then some <$> annotation fuel else valueType? fuel
  let some t := t | return (⟨.owned, x, .unknown⟩, ← expr fuel)
  let held ← if ← acceptSym "=" then do pure (.call "$set" [held, ← expr fuel]) else pure held
  pure (⟨.owned, x, t⟩, (mark.map (.call · [held])).getD held)

/-- Reads the values of a case up to its `)` (`caseValue`). -/
def caseValues : Nat → Nat → P (List (Param × Expr))
  | 0, _ => fail "a case too long"
  | n + 1, i => do
    if ← acceptSym ")" then return []
    let v ← caseValue n i
    if ← acceptSym "," then pure (v :: (← caseValues n (i + 1)))
    else
      expectSym ")"
      pure [v]

/-- Reads a case of an `enum` or a `union`, from its `case`, as the static
method that makes a value of it (#1810). -/
def caseMember (n : Nat) (sd : StructDecl) (ms : List Member) : P (StructDecl × List Member) := do
  let some t := (← get).caseType | fail "expected a field or a method"
  let line ← curLine
  let _ ← next
  let c ← nonDiscardName
  let parens ← acceptSym "("
  let ps ← if parens then caseValues n 1 else pure []
  let fd : FunDecl := ⟨c, ps.map (·.1), .struct sd.name, makerBody t.cases.length (ps.map (·.2)), none, false⟩
  modify fun st => { st with
    caseType := some { t with cases := t.cases ++ [(c, parens)] }
    declared := { owner := some sd.name, line, decl := fd, raises := false, static := true } :: st.declared }
  pure ({ sd with methods := sd.methods ++ [fd], statics := sd.statics ++ [sd.nextName c] }, ms ++ [.method sd.methods.length])

end MojoGrimoire.Parse
