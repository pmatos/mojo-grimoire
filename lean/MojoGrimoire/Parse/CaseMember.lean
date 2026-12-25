import MojoGrimoire.Parse.FunDecl

/-!
The parsing of the cases that an `enum` or a `union` declares (#1810).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads the values of a case up to its `)`: each a type, or a type after the
name `x:`, which the checker rejects. `i` counts them from 1. -/
def caseValues : Nat → Nat → P (List Param)
  | 0, _ => fail "a case too long"
  | n + 1, i => do
    if ← acceptSym ")" then return []
    let named := (← peek) matches some (.ident _) && (← peek2) == some (.sym ":")
    let x ← if named then do let x ← bindingName; expectSym ":"; pure x else pure (payloadName i)
    let t ← annotation n
    if ← acceptSym "," then pure (⟨.owned, x, t⟩ :: (← caseValues n (i + 1)))
    else
      expectSym ")"
      pure [⟨.owned, x, t⟩]

/-- Reads a case of an `enum` or a `union`, from its `case`, as the static
method that makes a value of it (#1810). -/
def caseMember (n : Nat) (sd : StructDecl) (ms : List Member) : P (StructDecl × List Member) := do
  let some t := (← get).caseType | fail "expected a field or a method"
  let line ← curLine
  let _ ← next
  let c ← nonDiscardName
  let parens ← acceptSym "("
  let ps ← if parens then caseValues n 1 else pure []
  let fd : FunDecl := ⟨c, ps, .struct sd.name, makerBody t.cases.length (ps.map (·.name)), none, false⟩
  modify fun st => { st with
    caseType := some { t with cases := t.cases ++ [(c, parens)] }
    declared := { owner := some sd.name, line, decl := fd, raises := false, static := true } :: st.declared }
  pure ({ sd with methods := sd.methods ++ [fd], statics := sd.statics ++ [sd.nextName c] }, ms ++ [.method sd.methods.length])

end MojoGrimoire.Parse
