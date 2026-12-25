import MojoGrimoire.Parse.Import

/-!
The calls of small functions of the library that become other expressions
before a program is parsed (#2079): `platform_map` and `get_function_name`.

Each takes its arguments in brackets, so all that it says is known without
the types of the program, and an expression that the language has already says
the same.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The tokens up to the bracket that closes the one before `ts`, and those
after it. -/
def bracketGroup (depth : Nat) : List Token → List Token × List Token
  | [] => ([], [])
  | t :: ts =>
    let closes := [.sym "]", .sym ")", .sym "}"].contains t.tok
    if closes && depth == 0 then ([], ts) else
    let depth := if closes then depth - 1 else if [.sym "[", .sym "(", .sym "{"].contains t.tok then depth + 1 else depth
    let (inside, after) := bracketGroup depth ts
    (t :: inside, after)

/-- The parts of `ts` between the commas outside its brackets, with those in
`part` before the first, last first. -/
def commaParts (depth : Nat) (part : List Token) : List Token → List (List Token)
  | [] => if part.isEmpty then [] else [part.reverse]
  | t :: ts =>
    if t.tok == .sym "," && depth == 0 then part.reverse :: commaParts 0 [] ts else
    let depth := if [.sym "[", .sym "(", .sym "{"].contains t.tok then depth + 1
      else if [.sym "]", .sym ")", .sym "}"].contains t.tok then depth - 1 else depth
    commaParts depth (t :: part) ts

/-- The value of the parameter `x` among the parts `ps`, if one gives it by its
name. -/
def namedPart (x : Name) (ps : List (List Token)) : Option (List Token) :=
  ps.findSome? fun
    | ⟨.ident y, _⟩ :: ⟨.sym "=", _⟩ :: value => if y == x then some value else none
    | _ => none

/-- What `platform_map[…]()` stands for: the value for Linux. That for macOS has
to be of the same type. Alone it is the second part of a pair whose first is the
call without it, which breaks a constraint. -/
def platformValue (line : Nat) (ps : List (List Token)) : Option (List Token) :=
  let at_ (ts : List Tok) : List Token := ts.map (⟨·, line⟩)
  match namedPart "linux" ps, namedPart "macos" ps with
  | some linux, some macos =>
    some (at_ [.sym "("] ++ linux ++ at_ [.ident "if", .ident "True", .ident "else"] ++ macos ++ at_ [.sym ")"])
  | some linux, none => some (at_ [.sym "("] ++ linux ++ at_ [.sym ")"])
  | none, some macos =>
    let others := ps.filter fun p => (namedPart "macos" [p]).isNone
    let brackets := if others.isEmpty then [] else at_ [.sym "["] ++ (at_ [.sym ","]).intercalate others ++ at_ [.sym "]"]
    some (at_ [.sym "(", .ident "platform_map"] ++ brackets ++ at_ [.sym "(", .sym ")", .sym ","] ++ macos ++
      at_ [.sym ")", .sym "[", .int 1, .sym "]"])
  | none, none => none

/-- What `get_function_name[f]()` stands for in a file with the tokens `toks`: the
name of a function as it is declared, once. -/
def functionNameValue (toks : List Token) (line : Nat) (ps : List (List Token)) : Option (List Token) := do
  let [part] := ps | none
  let path := part.takeWhile (·.tok != .sym "[")
  let ⟨.ident f, _⟩ ← path.getLast? | none
  let declared := (toks.zip (toks.drop 1)).countP fun (a, b) => a.tok == .ident "def" && b.tok == .ident f
  guard (declared == 1 && path.all fun t => t.tok == .sym "." || t.tok matches .ident _)
  pure [⟨.str f, line⟩]

/-- The tokens `toks` with `String(t"…")` for each t-string that is the message of
a call of `abort`, which makes a text of it. -/
def abortTexts (toks : List Token) : List Token :=
  let rec go : Nat → List Token → List Token
    | n + 1, f :: o :: t :: ts =>
      if f.tok == .ident "abort" && o.tok == .sym "(" && t.tok == .sym templateOpen then
        let (text, after) := ts.span (·.tok != .sym templateClose)
        match after with
        | e :: c :: rest => if c.tok == .sym ")" then
            [f, o, ⟨.ident "String", t.line⟩, o, t] ++ text ++ [e, c, c] ++ go n rest
          else f :: go n (o :: t :: ts)
        | _ => f :: go n (o :: t :: ts)
      else f :: go n (o :: t :: ts)
    | _, ts => ts
  go toks.length toks

/-- The functions of the prelude that a call may give empty brackets, which say no more
than none. -/
def openFunctions : List Name :=
  libraryFunctions ++ ["len", "ord", "print", "input", "hash", "iter", "next", "enumerate", "range", "reversed", "zip", "map"]

/-- The tokens `toks` without the empty brackets of the calls of `openFunctions`:
`max[](1, 2)` is `max(1, 2)`. -/
def withoutEmptyBrackets (toks : List Token) : List Token :=
  let rec go (before : Tok) : List Token → List Token
    | f :: o :: c :: p :: ts =>
      match f.tok with
      | .ident x =>
        if o.tok == .sym "[" && c.tok == .sym "]" && p.tok == .sym "(" && before != .sym "." && before != .ident "def" &&
            openFunctions.contains x && !bindsName x toks then f :: p :: go p.tok ts
        else f :: go f.tok (o :: c :: p :: ts)
      | t => f :: go t (o :: c :: p :: ts)
    | ts => ts
  termination_by ts => ts.length
  go .newline toks

/-- The tokens `toks` with what each call of a small function stands for in its
place, where the file imports the function, one of `imports`, and binds the
name nowhere else. A call that the model cannot read is outside the subset. -/
def smallCalls (imports : List Name) (toks : List Token) : Except SyntaxError (List Token) :=
  let toks := withoutEmptyBrackets toks
  let toks := if imports.contains "abort" && !bindsName "abort" toks then abortTexts toks else toks
  let known := ["platform_map", "get_function_name"].filter fun x =>
    imports.contains x && !bindsName x toks
  if known.isEmpty then pure toks else
  let value (f : Name) (line : Nat) (ps : List (List Token)) : Except SyntaxError (Option (List Token)) :=
    let outside : SyntaxError := ⟨line, s!"outside the subset: a call of `{f}` whose brackets hold more than a constant"⟩
    if f == "platform_map" then pure (platformValue line ps)
    else (functionNameValue toks line ps).elim (throw outside) (pure ∘ some)
  let rec go : Nat → Tok → List Token → Except SyntaxError (List Token)
    | n + 1, before, f :: o :: ts => do
      let .ident x := f.tok | return f :: (← go n f.tok (o :: ts))
      if !known.contains x || before == .sym "." || o.tok != .sym "[" then return f :: (← go n f.tok (o :: ts))
      let (inside, after) := bracketGroup 0 ts
      let (a :: b :: rest) := after | return f :: (← go n f.tok (o :: ts))
      if a.tok != .sym "(" || b.tok != .sym ")" then return f :: (← go n f.tok (o :: ts))
      match ← value x f.line (commaParts 0 [] inside) with
      | some v => return v ++ (← go n (.sym ")") rest)
      | none => return f :: (← go n f.tok (o :: ts))
    | _, _, ts => pure ts
  go toks.length .newline toks

end MojoGrimoire.Parse
