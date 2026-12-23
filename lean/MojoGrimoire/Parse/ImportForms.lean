import MojoGrimoire.Parse.Import

/-!
The forms of an import (#1817).

`import a.b as x` names modules, `from a.b import n as k, m` names of one
module, and `from a.b import *` all of them. The name of a module is a path
of identifiers joined by dots. After `from`, dots may start it: one stands
for the package of the file, and each further one for the package around
that. The names of a `from` may stand in parentheses, and only then may a
comma follow the last.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The name of a module as an import writes it: the number of dots that
start it, and its parts. -/
structure ModulePath where
  dots : Nat
  parts : List Name
  deriving DecidableEq, Repr

/-- An import: of modules, each perhaps under another name; of names of a
module, each perhaps under another name; or of every name of a module. -/
inductive ImportForm where
  | modules (ms : List (ModulePath × Option Name))
  | names (m : ModulePath) (ns : List (Name × Option Name))
  | star (m : ModulePath)
  deriving DecidableEq, Repr

/-- Reads the dots that start the name of a module. -/
def leadingDots : Nat → P Nat
  | 0 => pure 0
  | n + 1 => do
    if ← acceptSym "..." then return (← leadingDots n) + 3
    if ← acceptSym "." then return (← leadingDots n) + 1 else return 0

/-- Reads the parts of the name of a module. -/
def moduleParts : Nat → P (List Name)
  | 0 => fail "a module name too long"
  | n + 1 => do
    let x ← name
    if ← acceptSym "." then return x :: (← moduleParts n) else return [x]

/-- Reads the name after `as`, if there is one. -/
def importedAs : P (Option Name) := do
  if ← acceptKw "as" then return some (← name) else return none

/-- Reads the modules of an `import`. -/
def importedModules : Nat → P (List (ModulePath × Option Name))
  | 0 => fail "an import too long"
  | n + 1 => do
    if ← atSym "." then fail "a relative import needs `from`"
    let m : ModulePath := ⟨0, ← moduleParts n⟩
    let x ← importedAs
    if ← acceptSym "," then return (m, x) :: (← importedModules n) else return [(m, x)]

/-- Reads the names of a `from` import, up to the `)` that ends them if
they are in parentheses. -/
def fromNames (parens : Bool) : Nat → P (List (Name × Option Name))
  | 0 => fail "an import too long"
  | n + 1 => do
    let x ← name
    let k ← importedAs
    if ← acceptSym "," then
      if parens then if ← acceptSym ")" then return [(x, k)]
      return (x, k) :: (← fromNames parens n)
    if parens then expectSym ")"
    return [(x, k)]

/-- Reads an import, from its `import` or `from`, up to the end of its
line. -/
def importForm (n : Nat) : P ImportForm := do
  if ← acceptKw "import" then return .modules (← importedModules n)
  expectKw "from"
  let dots ← leadingDots n
  let parts ← if dots > 0 && (← atKw "import") then pure [] else moduleParts n
  expectKw "import"
  if ← acceptSym "*" then return .star ⟨dots, parts⟩
  return .names ⟨dots, parts⟩ (← fromNames (← acceptSym "(") n)

/-- The import that the tokens `ts` of a line write, with nothing after
it. -/
def readImport (ts : List Token) : Except SyntaxError ImportForm := do
  let (form, s) ← (importForm ts.length).run { toks := ts, lines := [], bodies := [] }
  match s.toks with
  | [] => pure form
  | t :: _ => if t.tok == .newline then pure form else throw ⟨t.line, "expected the end of the line"⟩

end MojoGrimoire.Parse
