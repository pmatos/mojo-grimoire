import MojoGrimoire.Parse.Lexer

/-!
Decorators before an import (#1600).

Two may stand before a `from` import, `@stable(recursive=True)` and `@__doc_inline`, and none
before an `import`. They say nothing about the program, so its tokens go on without them.
-/

namespace MojoGrimoire.Parse

/-- The message of a `@stable` before an import whose argument `recursive` is not `True`,
an error with a class. -/
def notRecursive : String := "'recursive' argument to @stable must be True"

/-- Whether the tokens `ts` hold a comma outside brackets with something after it, where `depth`
brackets are open. -/
def severalArguments (depth : Nat) : List Tok → Bool
  | [] => false
  | .sym "," :: ts => depth == 0 && !ts.isEmpty || severalArguments depth ts
  | .sym s :: ts => severalArguments (if ["(", "[", "{"].contains s then depth + 1
      else if [")", "]", "}"].contains s then depth - 1 else depth) ts
  | _ :: ts => severalArguments depth ts

/-- Whether the tokens `ts` of a `from` import give a name another one: `x as y`. -/
def renamesImported : List Tok → Bool
  | .ident x :: .ident "as" :: .ident y :: ts => x != y || renamesImported ts
  | _ :: ts => renamesImported ts
  | [] => false

/-- What is wrong with the decorator of the tokens `d`, its `@` left out, before the import of the
tokens `form`, and whether that is an error of the line of the import. -/
def importDecoratorError (d form : List Tok) : Option (String × Bool) :=
  let whole (name : String) : Option (String × Bool) :=
    if form.contains (.sym "*") then some (s!"@{name} is not supported on wildcard imports", true)
    else if renamesImported form then some (s!"@{name} is not supported on renamed imports ('import ... as ...')", true)
    else none
  if form.head? == some (.ident "import") then
    some ("'import' statement does not support decorators; remove the decorator", true)
  else match d with
    | [.ident "__doc_inline"] => whole "__doc_inline"
    | .ident "stable" :: .sym "(" :: .ident "recursive" :: .sym "=" :: value =>
      let value := value.dropLast
      if value.isEmpty || severalArguments 0 value then some ("@stable on import requires 'recursive=True' argument", false)
      else if value == [.ident "True"] || value == [.ident "True", .sym ","] then whole "stable(recursive=True)"
      else some (notRecursive, false)
    | .ident "stable" :: _ => some ("@stable on import requires 'recursive=True' argument", false)
    | _ => some ("'from' statement supports only the @stable and @__doc_inline decorators; remove the decorator", false)

/-- The lines of decorators that `ts` starts with, and the tokens after them. -/
def leadingDecorators : Nat → List Token → List (List Token) × List Token
  | 0, ts => ([], ts)
  | n + 1, ts =>
    if ts.head?.any (·.tok == .sym "@") then
      let line := ts.takeWhile (·.tok != .newline)
      let (lines, rest) := leadingDecorators n (ts.drop (line.length + 1))
      (line :: lines, rest)
    else ([], ts)

/-- The tokens `ts` without the decorators before imports, and the first error of one. -/
def withoutImportDecorators (ts : List Token) : List Token × Option SyntaxError :=
  go ts.length true none [] ts
where
  /-- The tokens from a place where a statement starts or not (`start`), after those of `done`, the
  last one first, and after the error `e`. -/
  go : Nat → Bool → Option SyntaxError → List Token → List Token → List Token × Option SyntaxError
    | 0, _, e, done, ts => (done.reverse ++ ts, e)
    | _, _, e, done, [] => (done.reverse, e)
    | n + 1, start, e, done, t :: ts =>
      let (lines, rest) := if start then leadingDecorators ts.length (t :: ts) else ([], t :: ts)
      if lines.isEmpty then go n (t.tok matches .newline | .indent _ | .dedent) e (t :: done) ts else
      let form := (rest.takeWhile fun t => t.tok != .newline && t.tok != .sym ";").map (·.tok)
      if form.head? == some (.ident "import") || form.head? == some (.ident "from") then
        let wrong := lines.findSome? fun line =>
          (importDecoratorError ((line.drop 1).map (·.tok)) form).map fun (message, atImport) =>
            ⟨((if atImport then rest else line).head?.getD t).line, message⟩
        go n false (e <|> wrong) done rest
      else go n (t.tok matches .newline | .indent _ | .dedent) e (t :: done) ts

end MojoGrimoire.Parse
