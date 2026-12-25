import MojoGrimoire.Comptime.Evaluate
import MojoGrimoire.Print.Comptime

/-!
Arguments in brackets and the parameters they go to.

Arguments without a name go to the parameters in order, the ones left over
to the variadic one if there is one, and the others to the parameters they
name. `_`, and `...` for all that are left, leave a parameter open. What is
open then comes from the types of the arguments of the call, or from a
default value (`tests/sweep/comptime-params/README.md`), or from more brackets
(`tests/sweep/open-types/README.md`).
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

/-- Whether brackets after a name for `m` are the subscript of a value, and not
the arguments of a declaration. A function takes none. -/
def Meaning.subscripts : Meaning → Bool
  | .value _ .unknown | .value _ (.fn ..) => false
  | .value .. => true
  | _ => false

/-- The part of the value `x` that the text `x[at=3].n` names, whose suffixes
are `parts`. Nothing written there tells such a constant from a declaration with
parameters (`MojoGrimoire.Parse.appliedPlace`). -/
def subscriptOf (x : Name) (parts : List Suffix) : Option Place :=
  parts.foldlM (init := Place.var x) fun p part => match part with
    | .member k => some (.field p k)
    | .brackets [(none, e)] => some (.index p e)
    | .brackets args => some (.index p (indices (args.map fun (x, e) => x.elim e (keywordArg · e))))
    | .called => none

/-- Whether the argument leaves open every parameter that no other one gives. -/
def isRest (a : BracketArg) : Bool := a.2 == .place (.var "...") || a.2 == .place (.var "*")

/-- The arguments in brackets that the index `i` of a place is. -/
def indexArgs (i : Expr) : List BracketArg := ((indices? i).getD [i]).map splitKeyword

/-- Whether the argument leaves its parameter open. -/
def isOpen (a : BracketArg) : Bool := a.2 == .place (.var "_") || isRest a

/-- The arguments in brackets that go to each of the parameters `ps`, in
their order, or the error of one that goes to none. `taken` counts the
arguments without a name that are left. -/
def assignArgs (g : Name) (ps : List CtParam) (args : List BracketArg) :
    Except CheckError (List (CtParam × List Expr)) := do
  let plain := (args.filter (·.1.isNone)).filter (!isRest ·)
  let slots := ps.filter (·.kind.byPosition)
  let variadic := ps.any (·.kind == .variadic)
  if plain.length > slots.length && (!variadic || (plain.drop slots.length).any (isOpen ·)) then
    throw (.arityMismatch g slots.length plain.length)
  let named := args.filterMap fun a => a.1.map (·, a.2)
  for (x, _) in named do
    match ps.find? (·.name == x) with
    | none => throw (.unexpectedKeyword x)
    | some p => if p.kind == .positional || (slots.take plain.length).any (·.name == p.name) || named.countP (·.1 == x) > 1 then
        throw (.unexpectedKeyword x)
  let given (p : CtParam) : List Expr :=
    let own : List BracketArg := match p.kind with
      | .either | .positional => ((slots.zip plain).filter fun (q, _) => q.name == p.name).map fun (_, a) => a
      | .variadic => plain.drop slots.length
      | _ => []
    let byName : List BracketArg := (named.filter fun (x, _) => x == p.name).map fun (_, e) => (none, e)
    ((own ++ byName).filter fun a => !isOpen a).map fun a => a.2
  pure (ps.map fun p => (p, given p))

/-- The parameters among `ps` that the arguments in brackets `args` leave open:
those in whose place `_` stands, with `...` all that nothing gives, and
otherwise those before `//` that nothing gives. -/
def leftOpen (ps : List CtParam) (args : List BracketArg) : List Name :=
  let plain := (args.filter (·.1.isNone)).filter (!isRest ·)
  let slots := (ps.filter (·.kind.byPosition)).zip plain
  let named := args.filterMap fun a => a.1.map (·, a)
  (ps.filter fun p =>
    match (slots.find? (·.1.name == p.name)).map (·.2) <|> named.lookup p.name with
    | some a => isOpen a
    | none => args.any (isRest ·) || p.kind == .inferred).map (·.name)

/-- The text of an argument in brackets in the name of an instance, where
`table` gives the normal forms of unknown values. -/
def meaningText (table : Name → Option Norm) : Meaning → String
  | .value e _ => valueText e
  | .type t => Print.tyText t
  | .traits ks => " & ".intercalate ks
  | .later k .. | .nested k => k
  -- The text tells two open types apart, not what they are.
  | .family k given closed => s!"{k}[{", ".intercalate (boundTexts given)}; {", ".intercalate closed}]"
  | .handle t | .question t _ | .fieldTypes t => Print.tyText t
  | .types _ ts _ => ", ".intercalate (ts.map Print.tyText)
  | .dynamic | .held _ | .uncaptured | .pack .. => "?"
where
  /-- The texts of parameters with their values. -/
  boundTexts : List (Name × Meaning) → List String
    | [] => []
    | (x, m) :: rest => s!"{x}={meaningText table m}" :: boundTexts rest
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

/-- The name in the program of the declaration `x` with the parameters
`params`: `x` itself when it has none. -/
def instanceIdent (x : Name) (params : List (Name × Meaning)) : M Name := do
  if params.isEmpty then return x
  let st ← get
  let taken (y : Name) := st.source.structs.any (·.name == y) || st.source.funs.any (·.name == y)
  let y := s!"{x.replace "." "_"}__v{st.instances.length}"
  pure (if taken y then y ++ "_" else y)

/-- The key of the declaration `x` with the parameters `params`. -/
def instanceKey (x : Name) (params : List (Name × Meaning)) : M String := do
  let st ← get
  pure (x ++ "[" ++ ", ".intercalate (params.map fun (_, m) => meaningText st.table m) ++ "]")

/-- Records the types that the type parameters among `params` stand for in the
declaration `x` of the program, `S.m` for a method. -/
def recordTypes (x : Name) (params : List (Name × Meaning)) : M Unit := do
  let ts := params.filterMap fun p => if let .type t := p.2 then some t else none
  unless ts.isEmpty do
    modify fun st => { st with out := { st.out with typeArgs := (x, ts) :: st.out.typeArgs } }

end MojoGrimoire.Comptime
