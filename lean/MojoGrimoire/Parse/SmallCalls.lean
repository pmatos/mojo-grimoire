import MojoGrimoire.Parse.Import

/-!
The calls of small functions of the library that become other expressions
before a program is parsed (#2079): `platform_map`, `get_function_name`,
`get_linkage_name` and the limits of `std.utils.numerics`.

Each takes its arguments in brackets, so all that it says is known without
the types of the program, and an expression that the language has already says
the same. `max_finite[DType.float32]()` is `Scalar[DType.float32].max_finite`.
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

/-- Whether the parts `ps` fit the brackets of `platform_map`: the values for
`linux` and `macos` by name, and what the program wants to do as a text in front or as
`operation`, each once. -/
def platformParts (ps : List (List Token)) : Bool :=
  let named := ps.filterMap fun
    | ⟨.ident x, _⟩ :: ⟨.sym "=", _⟩ :: _ => some x
    | _ => none
  let front := ps.length - named.length
  front ≤ 1 && named.eraseDups.length == named.length && named.all ["linux", "macos", "operation"].contains &&
    !(front == 1 && (named.contains "operation" || (ps.head?.bind (·.head?)).any fun t => match t.tok with
      | .ident _ | .str _ => false
      | _ => true))

/-- What `platform_map[…]()` stands for: the value for Linux. That for macOS has
to be of the same type. -/
def platformValue (line : Nat) (ps : List (List Token)) : Option (List Token) := do
  guard (platformParts ps)
  let at_ (ts : List Tok) : List Token := ts.map (⟨·, line⟩)
  let linux ← namedPart "linux" ps
  let value := match namedPart "macos" ps with
    | some macos => linux ++ at_ [.ident "if", .ident "True", .ident "else"] ++ macos
    | none => linux
  pure (at_ [.sym "("] ++ value ++ at_ [.sym ")"])

/-- What `get_function_name[f]()` stands for in a file with the tokens `toks`: the
name of a function as it is declared, once. -/
def functionNameValue (toks : List Token) (line : Nat) (ps : List (List Token)) : Option (List Token) := do
  let [part] := ps | none
  let path := part.takeWhile (·.tok != .sym "[")
  let ⟨.ident f, _⟩ ← path.getLast? | none
  let declared := (toks.zip (toks.drop 1)).countP fun (a, b) => a.tok == .ident "def" && b.tok == .ident f
  guard (declared == 1 && path.all fun t => t.tok == .sym "." || t.tok matches .ident _)
  pure [⟨.str f, line⟩]

/-- What `get_function_name[f]()` and `get_linkage_name[f]()` stand for, the calls
named `f` with `inside` in brackets, where the tokens do not say it: a question of the handle of the
function (`MojoGrimoire.Comptime.askFunction`). -/
def handleQuestion (f : Name) (line : Nat) (inside : List (List Token)) : List Token :=
  let at_ (ts : List Tok) : List Token := ts.map (⟨·, line⟩)
  let question := if f == "get_linkage_name" then "linkage_name" else "display_name"
  at_ [.ident "reflect_fn", .sym "["] ++ (inside.intersperse (at_ [.sym ","])).flatten ++
    at_ [.sym "]", .sym ".", .ident question, .sym "(", .sym ")"]

/-- What the call `f[…]()` of a function of `std.utils.numerics` stands for: a
member of the type of the numbers with the constant `DType` in its brackets.
An infinity or a NaN is of a float type only. -/
def limitValue (f : Name) (line : Nat) (ps : List (List Token)) : Option (List Token) := do
  let [part] := ps | none
  let kind : String ← match (part.map (·.tok) : List Tok) with
    | [.ident "DType", .sym ".", .ident d] | [.sym ".", .ident d] => some d
    | _ => none
  let at_ (ts : List Tok) : List Token := ts.map (⟨·, line⟩)
  if kind == "bool" && (f == "max_finite" || f == "min_finite") then
    return at_ [.ident (if f == "max_finite" then "True" else "False")]
  let member (m : Name) : List Tok :=
    [.ident "Scalar", .sym "[", .ident "DType", .sym ".", .ident kind, .sym "]", .sym ".", .ident m]
  let float := kind.startsWith "float" || kind.startsWith "bfloat"
  let special (ts : List Tok) := if float then ts else
    [.ident f, .sym "[", .ident "False", .sym "]", .sym "(", .sym ")"]
  match f with
  | "max_finite" | "min_finite" => some (at_ (member f))
  | "max_or_inf" => some (at_ (member "max"))
  | "min_or_neg_inf" => some (at_ (member "min"))
  | "inf" => some (at_ (special (member "max")))
  | "neg_inf" => some (at_ (special (member "min")))
  | "nan" => some (at_ (special ([.sym "("] ++ member "max" ++ [.sym "-"] ++ member "max" ++ [.sym ")"])))
  | _ => none

/-- The names of `std.utils.numerics` that `limitValue` reads. -/
def limitFunctions : List Name :=
  ["max_finite", "min_finite", "max_or_inf", "min_or_neg_inf", "inf", "neg_inf", "nan"]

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

/-- The tokens `toks` with what each call of a small function stands for in its
place, where the file imports the function, one of `imports`, and binds the
name nowhere else. A call that the model cannot read is outside the subset. -/
def smallCalls (imports : List Name) (toks : List Token) : Except SyntaxError (List Token) :=
  let toks := if imports.contains "abort" && !bindsName "abort" toks then abortTexts toks else toks
  let known := ("platform_map" :: "get_function_name" :: "get_linkage_name" :: limitFunctions).filter fun x =>
    imports.contains x && !bindsName x toks
  if known.isEmpty then pure toks else
  let value (f : Name) (line : Nat) (ps : List (List Token)) : Except SyntaxError (Option (List Token)) :=
    let outside : SyntaxError := ⟨line, s!"outside the subset: a call of `{f}` whose brackets hold more than a constant"⟩
    if f == "platform_map" then pure (platformValue line ps)
    else if f == "get_function_name" then pure (some ((functionNameValue toks line ps).getD (handleQuestion f line ps)))
    else if f == "get_linkage_name" then pure (some (handleQuestion f line ps))
    -- What `limitValue` gives for a type without the value.
    else if ps.map (·.map (·.tok)) == [[.ident "False"]] then pure none
    else (limitValue f line ps).elim (throw outside) (pure ∘ some)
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
