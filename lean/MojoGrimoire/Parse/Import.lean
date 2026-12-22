import MojoGrimoire.Parse.Parser

/-!
The imports of a file (#1770).

`from std.hash import Hasher` brings a name of the standard library into
scope, for the whole file wherever the line stands. Only names that the
model has are read, each from the module that declares it, or a module that
exports it, under its own name. The prelude has all of them but `Hasher` and
`DictEntry`, so importing another changes nothing.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The names that a file may import, by module. -/
def importable : List (String × List Name) :=
  [("std.collections", ["Dict", "List", "Optional"]),
   ("std.collections.dict", ["Dict", "DictEntry"]),
   ("std.collections.optional", ["Optional"]),
   ("std.hash", ["Hashable", "Hasher", "hash"]),
   ("std.hash.hash", ["Hashable", "hash"]),
   ("std.hash.hasher", ["Hasher"])]

/-- Reads the name of a module, whose parts are joined by dots. -/
def moduleName : Nat → P String
  | 0 => fail "a module name too long"
  | n + 1 => do
    let x ← memberName
    if ← acceptSym "." then return x ++ "." ++ (← moduleName n) else return x

/-- Reads the names that a line imports from the module `m`, up to the `)`
that ends them if they are in parentheses. -/
def importedNames (m : String) (parens : Bool) : Nat → P Unit
  | 0 => fail "an import too long"
  | n + 1 => do
    let x ← name
    unless ((importable.lookup m).getD []).contains x do fail s!"outside the subset: an import of `{x}` from `{m}`"
    if ← atKw "as" then fail "outside the subset: an import under another name"
    if ← acceptSym "," then
      if parens then if ← acceptSym ")" then return
      importedNames m parens n
    else if parens then expectSym ")"

/-- Reads the line `from M import a, b`. -/
def importLine (n : Nat) : P Unit := do
  expectKw "from"
  let m ← moduleName n
  expectKw "import"
  importedNames m (← acceptSym "(") n
  expectNewline

/-- The names that the lines `from M import a, b` of a file import. -/
def importsOf (toks : List Token) : List Name :=
  let step (acc : Nat × List Name) (t : Token) : Nat × List Name :=
    match acc.1, t.tok with
    | _, .ident "from" => (1, acc.2)
    | 1, .ident "import" => (2, acc.2)
    | 2, .ident x => (2, x :: acc.2)
    | _, .newline => (0, acc.2)
    | n, _ => (n, acc.2)
  (toks.foldl step (0, [])).2

/-- What stands for the import of a name that the program `prog` declares
too, one of the file's `imports`: a second declaration of the name. -/
def importedTwice (prog : Program) (imports : List Name) : Option StructDecl :=
  ((prog.structs.map (·.name) ++ prog.funs.map (·.name)).find? imports.contains).map fun x =>
    { name := x, fields := [], copying := .none, fieldwiseInit := false, init := none, deinit := none, methods := [] }

end MojoGrimoire.Parse
