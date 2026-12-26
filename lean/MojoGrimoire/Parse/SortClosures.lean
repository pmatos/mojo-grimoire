import MojoGrimoire.Parse.SmallCalls
import MojoGrimoire.Parse.SortSource

/-!
`sort` by a function that captures variables (#1824).

Such a function is no value that a text for one type can take (`sortFunction?`), so its
sort is a function of the program that is generic over the type of the elements and over the
function, with the same steps. A call of `sort` whose order is a `lambda` or a `def` inside a
function, with captures, becomes a call of it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The function that sorts by a function with captures; `stable` says whether equal
elements keep their order. -/
def closureSort (stable : Bool) : Name := if stable then "_sortStableBy" else "_sortBy"

/-- Whether the tokens `ts` start with the brackets of the parameters of a function, and a
capture list that names something comes after them. -/
def hasCaptures (ts : List Token) : Bool :=
  match closedBrackets 0 ts with
  | some (_, o :: x :: _) => o.tok == .sym "{" && x.tok != .sym "}"
  | _ => false

/-- Whether `f` is a `def` of the file `toks` with captures. -/
def capturesAs (f : Name) : List Token → Bool
  | a :: b :: ts => (a.tok == .ident "def" && b.tok == .ident f && hasCaptures ts) || capturesAs f (b :: ts)
  | _ => false

/-- The name of the function that a call of `sort` in the file `toks` is of, if its order
captures variables. `ts` are the tokens after `sort`, whose brackets can hold `stable`. -/
def closureSortCall (toks ts : List Token) : Option (Name × List Token) := do
  let (inside, after) := if ts.head?.any (·.tok == .sym "[") then (closedBrackets 0 ts).getD ([], ts) else ([], ts)
  let stable ← match inside with
    | [] | [.sym "[", .ident "stable", .sym "=", .ident "False", .sym "]"] => some false
    | [.sym "[", .ident "stable", .sym "=", .ident "True", .sym "]"] => some true
    | _ => none
  guard (after.head?.any (·.tok == .sym "("))
  let (args, _) ← closedBrackets 0 after
  let [_, order] := commaParts 0 [] ((args.drop 1).dropLast.map (⟨·, 0⟩)) | none
  let closure : Bool := match order with
    | l :: rest => match l.tok with
      | .ident "lambda" => hasCaptures rest
      | .ident f => (rest.isEmpty || rest.map (·.tok) == [.sym "^"]) && capturesAs f toks
      | _ => false
    | [] => false
  guard closure
  pure (closureSort stable, after)

/-- The tokens `toks` of a file with each such call of `sort` (`closureSortCall`) in its
form. -/
def closureSorts (toks : List Token) : List Token :=
  if !toks.any (·.tok == .ident "sort") || bindsName "sort" toks then toks else
  let rec go : Nat → Tok → List Token → List Token
    | n + 1, before, t :: ts =>
      match if t.tok == .ident "sort" && before != .sym "." then closureSortCall toks ts else none with
      | some (g, after) => { t with tok := .ident g } :: go n (.ident g) after
      | none => t :: go n t.tok ts
    | _, _, ts => ts
  go toks.length .newline toks

/-- Whether a file with the tokens `toks` sorts by a function with captures. -/
def sortsByClosure (toks : List Token) : Bool :=
  (closureSorts toks).any fun t => [closureSort false, closureSort true].any (t.tok == .ident ·)

/-- The text of the sorts by a function with captures, for a list, an array and a view: the
steps of `sortFunction?`, each generic over the elements and the function. A function, so that
only a program that sorts this way makes the text. -/
def closureSortSource (_ : Unit) : String :=
  let steps := [("sort", closureSort false), ("sort_stable", closureSort true), ("sort_part", "_sortPart"),
    ("sort_less", "_sortLess"), ("sort_swap", "_sortSwap"), ("sort_insert", "_sortInsert"), ("sort_merge", "_sortMerge")]
  let one (kind : String × String × String) (step : Name × Name) : String :=
    let (more, changed, only) := kind
    let order := if step.1 == "sort_swap" then "" else ", Order: def(T, T) -> Bool"
    let named := [("Part", "_sortPart"), ("Less", "_sortLess"), ("Swap", "_sortSwap"), ("Insert", "_sortInsert"),
      ("Merge", "_sortMerge")].foldl (fun s (x, g) => s.replace (x ++ "(") (g ++ "(")) ((sortFunction? step.1 true).getD "")
    ((named.replace "def F(" s!"def {step.2}[T: Copyable & Deinitable{more}{order}, //](").replace "ref xs: L" changed).replace
      "(xs: L," s!"(xs: {only},"
  "\n".intercalate ([("", "mut xs: List[T]", "List[T]"), (", n: Int", "mut xs: Array[T, n]", "Array[T, n]"),
    ("", "xs: MutSpan[T, _]", "MutSpan[T, _]")].flatMap fun kind => steps.map (one kind))

end MojoGrimoire.Parse
