import MojoGrimoire.Parse.ExtensionMethods
import MojoGrimoire.Parse.LockSource

/-!
The names that a struct declares, with which the members of its extensions may clash (#2503).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What the struct of the item `i` declares: its parameters, its traits, and its members, each with
whether it is a method. For a trait, `defaults` are the members that a struct takes from it. -/
structure StructNames where
  params : List Name := []
  traits : List Name := []
  members : List (Name × Bool) := []
  defaults : List (Name × Bool) := []

@[inherit_doc StructNames]
def structNamesOf (i : Item) : StructNames := Id.run do
  let ts := afterDecorators i.tokens.length i.tokens
  let mut rest := ts.drop 2
  let mut params : List Name := []
  if rest.head?.any (·.tok == .sym "[") then
    let (group, after) := splitGroup (rest.drop 1)
    params := bracketNames group
    rest := after.drop 1
  let mut traits : List Name := []
  if rest.head?.any (·.tok == .sym "(") then
    let (group, after) := splitGroup (rest.drop 1)
    traits := ((splitParts (.sym ",") group.length group).filter fun e =>
      !e.any fun t => t.tok == .ident "where" || t.tok == .ident "not").flatMap listedNames
    rest := after.drop 1
  let body := (splitOutside (· == .sym ":") 0 [] rest).2.drop 1
  let body := if body.head?.any (·.tok == .newline) then (body.drop 2).dropLast else body
  let lines := (joinDecorators (fileScopePieces 0 [] body)).flatMap fun line =>
    if (memberKind line).any (·.2) then [line] else splitParts (.sym ";") line.length line
  let members := lines.flatMap fun line => match memberKind line with
    | some m => [m]
    | none => match (afterDecorators line.length line).map (·.tok) with
      | Tok.ident "var" :: rest => (patternNames ((rest.takeWhile (· != .sym ":")).map (⟨·, 0⟩))).map (·, false)
      | _ => []
  let given (line : List Token) : Bool := match (line.filter fun t => t.tok != .newline && !(t.tok matches .dedent)).getLast? with
    | some t => t.tok != .sym "..." && line.any fun t => t.tok == .sym "=" || (memberKind line).any (·.2)
    | none => false
  return { params, traits, members, defaults := (lines.filter given).filterMap memberKind }

/-- What the text of the lock `x` of the library declares. -/
def lockNames? (x : Name) : Option StructNames := do
  let ts ← (lex ("\n".intercalate (lockSource [x]))).toOption
  let pieces := (fileScopePieces 0 [] ts).map fun p => p.dropWhile (·.tok == .newline)
  let own ← pieces.find? fun p => (p.take 2).map (·.tok) == [.ident "struct", .ident x]
  return structNamesOf { form := .declares .struct x, line := 0, tokens := own }

end MojoGrimoire.Parse
