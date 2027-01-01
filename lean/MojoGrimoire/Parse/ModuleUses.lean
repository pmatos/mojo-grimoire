import MojoGrimoire.Parse.ExtensionViews

/-!
The names that an expression uses, in a program of several files (#1817).

Each one that a file declares becomes that of its declaration in the program, and each member
that an extension gives becomes one that says which extensions its use sees
(`MojoGrimoire.Parse.ExtensionViews`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether a name among the tokens `ts` of an expression refers to nothing in
the blocks `bs` and the file, nor to what the library has. -/
def namesNothing (bs : List Block) (ts : List Token) : Walk Bool := do
  let mut prev : Option Tok := none
  for t in ts do
    if let .ident x := t.tok then
      unless prev == some (.sym ".") || expressionWords.contains x || inPrelude x || bs.any (·.names.any (·.1 == x)) do
        if (← resolveName bs x) matches .ok none | .error _ then return true
    prev := some t.tok
  return false

/-- The tokens `ts` of an expression, or of anything else that binds no name
of its own, with each name that a file declares renamed. A name before `=` in
brackets is that of a parameter of what stands before them. -/
def renameUses (bs : List Block) (ts : List Token) : Walk (List Token) := do
  let mut out : Array Token := #[]
  let mut rest := ts
  let mut prev : Option Tok := none
  let mut inner : List (List Name) := []
  let mut callees : List (Option Tok) := []
  let mark := (← get).mark
  let extended := (← get).extended
  let owned := (← get).owned
  let items := (← read).items
  let isFunction (t : Option Tok) := items.any fun i => match i.form with
    | .declares .function f => t == some (.ident f)
    | _ => false
  for _ in ts do
    let t :: after := rest | break
    rest := after
    let next := after.head?.map (·.tok)
    match t.tok with
    | .ident x =>
      let nextName := match next with
        | some (.ident y) => !expressionWords.contains y
        | _ => false
      -- `raises` is a word of the type of a function after its `)` or another
      -- word of it, and else a name.
      let word := expressionWords.contains x && (x != "raises" || prev.any fun
        | .sym ")" => true
        | .ident y => !expressionWords.contains y
        | _ => false)
      if x == "Self" && !bs.isEmpty && !bs.any (·.type) then
        out := out.push ⟨.ident (redeclaredName mark x), t.line⟩
      else if next == some (.sym "=") && inPrelude x && callees.head?.any isFunction then
        out := out.push ⟨.ident (redeclaredName mark x), t.line⟩
      else if prev == some (.sym ".") && extended.contains x then
        out := out.push ⟨.ident (← seenMember bs x after), t.line⟩
      else if prev == some (.sym ".") && owned.any (·.1 == x) then
        for (_, s) in owned.filter (·.1 == x) do lookAtStruct bs s
        out := out.push t
      else if prev == some (.sym ".") then
        out := out.push ⟨.ident (← shownMethod bs x after), t.line⟩
      else if word || (next == some (.sym "=") && !inner.isEmpty) ||
          (conventionWords.contains x && nextName) || inner.any (·.contains x) then
        out := out.push t
      else
        noteShown bs x
        match ← resolveName bs x with
        | .error e => out := out.push ⟨.ident (← reportName e), t.line⟩
        | .ok (some e) =>
          if let .declared f y := e then
            useStarred f y
            if !extended.isEmpty && (next == some (.sym "(") || next == some (.sym "[")) then lookAtStruct bs y
          let (y, rest') ← followPath t.line ts.length e after
          out := out.push ⟨.ident y, t.line⟩
          rest := rest'
        | .ok none =>
          let known := importable.any (·.2.contains x) && !inPrelude x
          let y := if known && !(bs.any (·.names.any (·.1 == x))) then x ++ mark ++ "0_" else x
          out := out.push ⟨.ident y, t.line⟩
    | .sym "(" | .sym "[" | .sym "{" =>
      inner := comprehensionNames after :: inner
      callees := (if t.tok == .sym "[" then prev else none) :: callees
      out := out.push t
    | .sym ")" | .sym "]" | .sym "}" =>
      inner := inner.drop 1
      callees := callees.drop 1
      out := out.push t
    | _ => out := out.push t
    prev := some t.tok
  return out.toList

end MojoGrimoire.Parse
