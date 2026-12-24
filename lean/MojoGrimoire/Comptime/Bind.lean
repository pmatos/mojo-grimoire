import MojoGrimoire.Comptime.Evaluate
import MojoGrimoire.Print.Comptime

/-!
Arguments in brackets and the parameters they go to.

Arguments without a name go to the parameters in order, the ones left over
to the variadic one if there is one, and the others to the parameters they
name. `_`, and `*` for all that are left, leave a parameter open. What is
open then comes from the types of the arguments of the call, or from a
default value (`tests/sweep/comptime-params/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The parts of a name with brackets or members, `P[3].T`: the name it
starts with, and what follows it, which may be a call with no arguments. -/
inductive Suffix where
  | brackets (args : List BracketArg)
  | member (x : Name)
  | called

/-- Reads the suffixes of a name up to the end of its text. -/
def suffixes : Nat → P (List Suffix)
  | 0 => fail "a name too long"
  | n + 1 => do
    if ← acceptSym "[" then
      let args ← bracketArgs (expr (n + 1)) (annotation (n + 1)) (n + 1)
      return .brackets args :: (← suffixes n)
    if ← acceptSym "." then
      let x ← memberName
      return .member x :: (← suffixes n)
    if ← acceptSym "(" then
      expectSym ")"
      return .called :: (← suffixes n)
    unless (← peek).all (· == .newline) do fail "expected the end of the line"
    return []

/-- The name that the text `s` starts with and its suffixes, when it is a
name with brackets or members (`MojoGrimoire.Parse.bracketText`), or one that
starts with `type_of(…)`. A library type that no program can name
(`hiddenFileTypes`) is one name. -/
def nameParts (s : Name) : Option (Name × List Suffix) := do
  guard ((s.contains '[' || s.contains '.' || isTypeOf s) && !s.startsWith "$" && !(staticName :: hiddenFileTypes).contains s)
  let toks ← (lex s).toOption
  if isTypeOf s then
    let (inner, rest) ← closedBrackets 0 (toks.drop 1)
    let (parts, _) ← ((suffixes (10 * toks.length + 100)).run { toks := rest, lines := [], bodies := [] }).toOption
    return (typeOfWord ++ spell none inner, parts)
  let read : P (Name × List Suffix) := do
    let x ← word
    return (x, ← suffixes (10 * toks.length + 100))
  let (r, _) ← (read.run (textState s toks)).toOption
  return r

/-- The arguments in brackets that the index `i` of a place is. -/
def indexArgs (i : Expr) : List BracketArg := ((indices? i).getD [i]).map splitKeyword

/-- Whether the argument leaves its parameter open. -/
def BracketArg.isOpen (a : BracketArg) : Bool := a.2 == .place (.var "_") || a.2 == .place (.var "*")

/-- The arguments in brackets that go to each of the parameters `ps`, in
their order, or the error of one that goes to none. `taken` counts the
arguments without a name that are left. -/
def assignArgs (g : Name) (ps : List CtParam) (args : List BracketArg) :
    Except CheckError (List (CtParam × List Expr)) := do
  let plain := (args.filter (·.1.isNone)).filter fun a => a.2 != .place (.var "*")
  let slots := ps.filter fun p => p.kind == .either
  let variadic := ps.any (·.kind == .variadic)
  if plain.length > slots.length && !variadic then
    throw (.arityMismatch g slots.length plain.length)
  let named := args.filterMap fun a => a.1.map (·, a.2)
  for (x, _) in named do
    match ps.find? (·.name == x) with
    | none => throw (.unexpectedKeyword x)
    | some p => if (slots.take plain.length).any (·.name == p.name) || named.countP (·.1 == x) > 1 then
        throw (.unexpectedKeyword x)
  let given (p : CtParam) : List Expr :=
    let own : List BracketArg := match p.kind with
      | .either => ((slots.zip plain).filter fun (q, _) => q.name == p.name).map fun (_, a) => a
      | .variadic => plain.drop slots.length
      | _ => []
    let byName : List BracketArg := (named.filter fun (x, _) => x == p.name).map fun (_, e) => (none, e)
    ((own ++ byName).filter fun a => !BracketArg.isOpen a).map fun a => a.2
  pure (ps.map fun p => (p, given p))

/-- The text of an argument in brackets in the name of an instance, where
`table` gives the normal forms of unknown values. -/
def meaningText (table : Name → Option Norm) : Meaning → String
  | .value e _ => valueText e
  | .type t => Print.tyText t
  | .traits ks => " & ".intercalate ks
  | .later k .. | .family k | .nested k => k
  | .handle t | .question t _ | .fieldTypes t => Print.tyText t
  | .types _ ts _ => ", ".intercalate (ts.map Print.tyText)
  | .dynamic | .held _ | .uncaptured | .pack .. => "?"
where
  /-- The text of a value, without the conversions that give its type. -/
  valueText : Expr → String
    | .call "Int" [e] | .call "Bool" [e] | .call "String" [e] => valueText e
    | e@(.str _) => Print.exprText 0 e
    | e => (norm table false e).key

/-- The type of a value that is `t` where nothing else is expected: a string
literal becomes a `String`. -/
def settledTy : Ty → Ty
  | .str _ => .string
  | t => t

end MojoGrimoire.Comptime
