import MojoGrimoireGen.Basic

/-!
The generator of single statements for a fixed setup (#1427). The other
generators make whole programs that the model accepts. This one fills holes
in the text of a statement, with no regard to types, so that most of its
statements hold several errors, or read several places in an order that
matters. `tests/conformance/generated/` holds the setups, whose variables and
functions the statements use.

A grammar is a table of snippets of Mojo. A hole `{N}` in a snippet stands
for one of the words `N`, or else for an expression of the kind `N`.
-/

namespace MojoGrimoireGen.Statements

/-- A grammar of statements. -/
structure Grammar where
  /-- The words that may fill a hole of each name. They have no holes. -/
  words : List (String × List String)
  /-- For each kind of expression, its snippets whose holes take words
  only, each with its weight. -/
  leaves : List (String × List (Nat × String))
  /-- For each kind of expression, its snippets with smaller expressions. -/
  branches : List (String × List (Nat × String))
  /-- The statements, all equally likely. -/
  statements : List String

/-- The entry of `table` for `name`, or no choices. -/
def choices {α : Type} (table : List (String × List α)) (name : String) : List α :=
  (table.lookup name).getD []

/-- The text before the first hole of `snippet`, and each hole's name with
the text after it. -/
def holes (snippet : String) : String × List (String × String) :=
  match snippet.splitOn "{" with
  | [] => ("", [])
  | first :: rest => (first, rest.map fun piece =>
      match piece.splitOn "}" with
      | name :: after => (name, "}".intercalate after)
      | [] => ("", ""))

/-- `snippet` with each hole filled by a word, or else by `expr`. -/
def fill (g : Grammar) (expr : String → G String) (snippet : String) : G String := do
  let (first, rest) := holes snippet
  let mut out := first
  for (name, after) in rest do
    let filled ← match choices g.words name with
      | [] => expr name
      | words => pick words ""
    out := out ++ filled ++ after
  pure out

/-- An expression of the kind `kind` with at most `depth` others around its
innermost one. -/
def expr (g : Grammar) : Nat → String → G String
  | 0, kind => do
    let leaf ← weighted ((choices g.leaves kind).map fun (w, s) => (w, pure s)) (pure "")
    fill g (fun _ => pure "") leaf
  | depth + 1, kind => do
    let all := choices g.leaves kind ++ choices g.branches kind
    let snippet ← weighted (all.map fun (w, s) => (w, pure s)) (pure "")
    fill g (expr g depth) snippet

/-- A statement, whose expressions have a depth of 0 to 2 each. -/
def statement (g : Grammar) : G String := do
  let snippet ← pick g.statements ""
  fill g (fun kind => do expr g (← pick [0, 1, 1, 2] 0) kind) snippet

/-- What is wrong with the table: a hole that nothing fills, or one for an
expression in a leaf, which would be left empty. -/
def problems (g : Grammar) : List String :=
  let isWord := fun n => !(choices g.words n).isEmpty
  let isKind := fun n => !(choices g.leaves n).isEmpty
  let unfilled := fun (ok : String → Bool) (s : String) =>
    (holes s).2.filterMap fun (n, _) => if ok n then none else some s!"\{{n}} in {s}"
  let inLeaves := g.leaves.flatMap fun (_, ss) => ss.flatMap fun (_, s) => unfilled isWord s
  let inBranches := g.branches.flatMap fun (_, ss) =>
    ss.flatMap fun (_, s) => unfilled (fun n => isWord n || isKind n) s
  let inStatements := g.statements.flatMap (unfilled fun n => isWord n || isKind n)
  inLeaves ++ inBranches ++ inStatements

end MojoGrimoireGen.Statements
