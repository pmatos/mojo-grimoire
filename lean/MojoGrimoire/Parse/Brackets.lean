import MojoGrimoire.Core.StaticTuple
import MojoGrimoire.Parse.Monad
import MojoGrimoire.Check.PointerTypes
import MojoGrimoire.Core.Foreign
import MojoGrimoire.Print.Type
import MojoGrimoire.Core.Comptime
import MojoGrimoire.Core.Pack
import MojoGrimoire.Core.SpreadLanes
import MojoGrimoire.Core.AtomicRules

/-!
The arguments in brackets of a declaration with parameters (#1814), as in
`Box[Int]`, `f[n + 1, b=True](x)` and `Array[T, n]`.

Which of them are types and which are values depends on the declaration, so
the parser keeps their text, in one spelling whatever spaces the file has:
`Box[Int]` is a type named by its text, and `f[n + 1, b=True]` a name.
Whether the text is one of arguments is known where it is read: each is a
value, a type, or `_`, `*` or `...` for one that is left out, after the name of
its parameter and `=` if it has one. After `...` every argument has a name.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The spelling of a token inside brackets. -/
def spellToken : Tok → String
  | .ident x => x
  | .int n => toString n
  | .float d => s!"{d.coefficient}e{d.exponent}"
  | .str s => Print.stringText s
  | .sym s => s
  | .newline | .indent _ | .dedent => ""

/-- Whether a value may end with the token `t`, so that `-`, `*` or `[`
after it goes on with that value. -/
def endsValue : Tok → Bool
  | .ident x => !["and", "or", "not", "if", "else", "in", "is", "comptime"].contains x
  | .int _ | .float _ | .str _ => true
  | .sym s => s == ")" || s == "]"
  | _ => false

/-- Whether a space stands between the tokens `a` and `b`, where `before` is
the token before `a`. -/
def spaced (before : Option Tok) (a b : Tok) : Bool :=
  let closing := [.sym "]", .sym ")", .sym ",", .sym ".", .sym ":", .sym "="].contains b
  let opening := [.sym "[", .sym "(", .sym ".", .sym "~", .sym "="].contains a
  let bracket := (b == .sym "[" || b == .sym "(") && endsValue a
  let unary := (a == .sym "-" || a == .sym "+" || a == .sym "*") && !before.any endsValue
  !(closing || opening || bracket || unary)

/-- The text of the tokens `ts` in one spelling, where `before` is the token
before them. -/
def spell (before : Option Tok) : List Tok → String
  | [] => ""
  | [a] => spellToken a
  | a :: b :: ts =>
    spellToken a ++ (if spaced before a b then " " else "") ++ spell (some a) (b :: ts)

/-- The tokens up to the bracket that closes the first `depth` that are
open, with it, and those after it. -/
def closedBrackets : Nat → List Token → Option (List Tok × List Token)
  | _, [] => none
  | depth, t :: ts =>
    let depth := if [.sym "[", .sym "("].contains t.tok then depth + 1
      else if [.sym "]", .sym ")"].contains t.tok then depth - 1 else depth
    if depth == 0 then some ([t.tok], ts) else
      (closedBrackets depth ts).map fun (inner, rest) => (t.tok :: inner, rest)

/-- The name by which a call names the function or the method that the program keeps under `key`. -/
def keyCallName (key : Name) : Name := (((key.splitOn "#").headD key).splitOn ".").getLastD key

/-- The line of the first use of one of the generic functions and methods `fs`
(`signatureKey`) among the tokens, `f[Optional[Int]]`, whose brackets hold the
application of a type other than a list or an array. -/
def appliedArgumentLine (fs : List Name) : List Token → Option Nat
  | [] => none
  | t :: ts =>
    let applies (a b : Tok) : Bool := b == .sym "[" && match a with
      | .ident n => n != "List" && n != "Array"
      | _ => false
    let found : Bool := match t.tok with
      | .ident f => (fs.any fun k => keyCallName k == f) && ts.head?.any (·.tok == .sym "[") &&
        (closedBrackets 0 ts).any fun (inner, _) => (inner.zip (inner.drop 1)).any fun (a, b) => applies a b
      | _ => false
    if found then some t.line else appliedArgumentLine fs ts

/-- An argument in brackets: the name of its parameter, if it is written,
and the value or the type (`typeValue`). One left out is the name `_`, `*` or
`...`. -/
abbrev BracketArg := Option Name × Expr

/-- Reads what `p` does when `,` or the closing `]` follows it, and nothing
otherwise. -/
def wholeArg {α : Type} (p : P α) : P (Except SyntaxError α) := do
  match p.run (← get) with
  | .error e => pure (.error e)
  | .ok (a, st) =>
    if st.toks.head?.any fun t => t.tok == .sym "," || t.tok == .sym "]" then
      set st
      pure (.ok a)
    else pure (.error ⟨st.toks.head?.elim 0 (·.line), "expected `]`"⟩)

/-- Reads one argument in brackets, with `value` and `type` as the readers of
a value and of a type. `*x` gives all that a parameter `*x` stands for
(`unpackCall`, #1917). -/
def bracketArg (value : P Expr) (type : P Ty) : P BracketArg := do
  let x ← match ← peek, ← peek2 with
    | some (.ident x), some (.sym "=") => do let _ ← next; let _ ← next; pure (some x)
    | _, _ => pure none
  match ← peek, ← peek2 with
  | some (.sym "*"), some (.sym ",") | some (.sym "*"), some (.sym "]") =>
    let _ ← next
    return (x, .place (.var "*"))
  | some (.sym "*"), _ =>
    let _ ← next
    if x.isSome then fail "expected an expression"
    return (none, .call unpackCall [← value])
  | some (.sym "..."), _ =>
    if x.isSome then fail "expected an expression"
    let _ ← next
    return (x, .place (.var "..."))
  | _, _ => pure ()
  match ← wholeArg value with
  | .ok e => pure (x, e)
  | .error e => match ← wholeArg type with
    | .ok t => pure (x, typeValue t)
    | .error _ => throw e

/-- Reads the arguments in brackets after their `[`, up to their `]`. -/
def bracketArgs (value : P Expr) (type : P Ty) : Nat → P (List BracketArg)
  | 0 => fail "too many arguments in brackets"
  | n + 1 => do
    if ← acceptSym "]" then return []
    let a ← bracketArg value type
    if ← acceptSym "," then
      let rest ← bracketArgs value type n
      if a.2 == .place (.var "...") && rest.any (·.1.isNone) then
        fail "parameter after `...` must be passed by keyword"
      return a :: rest
    expectSym "]"
    return [a]

/-- The generic types of the library that a file names only once it imports
them. -/
def importedGenerics : List Name := ["Set", "DictEntry", "StringDict", "Variant", "StaticTuple", "IndexList", "Counter", "CountTuple", "Deque",
  "LinkedList", "BinaryHeap", "BitSet", "Atomic", "DictKeyError", "EmptyOptionalError", hashBuilder] ++ importedOwners

/-- The generic types that the parser reads applied to type arguments
(`appliedTy`), beside `List` and `Array`. -/
def appliedGenerics : List Name := ["Tuple", "Optional", "Dict"]

/-- The generic types that may have their arguments by name, or `...` for those
that are left out: they are written as their text then. -/
def spelledGenerics : List Name :=
  ["Array", "Optional", "Dict", "Set", "StaticTuple", "IndexList", "Counter", "Deque", "LinkedList", "BinaryHeap", "BitSet"]

/-- Whether the tokens `ts`, which begin with a bracket, have an argument by
name or `...` in it (`spelledGenerics`). `depth` counts the brackets around. -/
def spelledOut (depth : Nat) : List Token → Bool
  | [] => false
  | t :: ts => match t.tok, ts.head?.map (·.tok) with
    | .sym "[", _ | .sym "(", _ => spelledOut (depth + 1) ts
    | .sym "]", _ | .sym ")", _ => depth > 1 && spelledOut (depth - 1) ts
    | .sym "...", _ => depth == 1 || spelledOut depth ts
    | .ident _, some (.sym "=") => depth == 1 || spelledOut depth ts
    | _, _ => spelledOut depth ts

/-- The type of the library `s` that counts something, applied to `ts` by position. An
`IndexList` takes the type of its numbers only by name, so a second argument is one more than it has
(#2060), but for the type in the name of the list itself (`indexListName`). -/
def sizedArguments (s : Name) (ts : List Ty) : Ty :=
  let named : Bool := match ts with
    | [_, .num k] => k != .int .int
    | _ => false
  appliedTy s (if s == "IndexList" && ts.length == 2 && !named then ts ++ [literalTy 0] else ts)

/-- Reads what follows the type in the brackets of an `Atomic`, up to their `]`: nothing, or
the `scope`, whose text is an argument of the type unless it is empty (#1906). A text
without that name is an argument too many, as a type there is. -/
def atomicScope : P (List Ty) := do
  if ← acceptSym "]" then return []
  expectSym ","
  let named := (← peek) == some (.ident "scope")
  if named then
    let _ ← next
    expectSym "="
  let some (.str text) ← peek | fail "expected a text"
  let _ ← next
  expectSym "]"
  if !named then return [.num (.int .int)]
  return if text == "" then [] else [.struct (scopeStart ++ text.quote)]

/-- Reads the arguments of an `Atomic` after its `[`: the type, read by `type`, and what
`atomicScope` reads, or other types, read by `more`, which are too many. -/
def atomicArguments (type : P Ty) (more : P (List Ty)) : P (List Ty) := do
  let t ← type
  return t :: (← atomicScope <|> (do expectSym ","; more))

/-- Whether the size among the arguments `ts` of the type `s`, a `StaticTuple`, an `IndexList` or a
`BitSet`, is no name, which would be that of a constant. -/
def knownSize (s : Name) (ts : List Ty) : Bool :=
  (if s == "StaticTuple" then ts.getLast? else ts.head?).all fun t => t.hidden.isSome || !t matches .struct _

/-- Whether `s` is such a type where the parser stands: also one of
`libraryGenerics` in the library's own text. -/
def appliesHere (s : Name) : P Bool := do
  let st ← get
  pure (if importedGenerics.contains s then st.imports.contains s
    else appliedGenerics.contains s || (st.library && (libraryArity s).isSome))

/-- What the name `s` before brackets begins the text of. In a file that does
not import it, `DictEntry[K, V]` is the type named `DictEntry [K, V]`, which
only the program itself can declare. -/
def ownName (s : Name) : P Name := do
  pure (if importedGenerics.contains s && !(← get).imports.contains s then s ++ " " else s)

/-- The tokens `ts` in brackets, where the names before brackets begin texts
as in `ownName`. -/
def spelledNames (ts : List Tok) : P (List Tok) := do
  let after := ts.drop 1 ++ [.newline]
  (ts.zip after).mapM fun
    | (.ident x, .sym "[") => return .ident (← ownName x)
    | (t, _) => pure t

/-- Whether the text `s` applies the generic type `g` of the library: a
bracket follows its name directly, which begins no later than the word it
ends. -/
def appliesIn (g : Name) (s : String) : Bool :=
  (s.splitOn (g ++ "[")).dropLast.any fun before =>
    !before.toList.getLast?.any fun c => c.isAlphanum || c == '_'

/-- Where the reading of the text `s` of a name begins, whose tokens are
`toks`: the names that the file of the text imports are those that the text
applies as such (`ownName`), and the types of C (#2086). -/
def textState (s : String) (toks : List Token) : PState :=
  let names := importedGenerics ++ foreignTextName :: opaqueNames.map (·.1)
  { toks, lines := [], bodies := [], imports := names.filter (appliesIn · s) }

/-- Reads brackets with arguments, from their `[`, and gives their text. The
arguments are read with `value` and `type` too, so that brackets that hold
anything else are a syntax error, as are two for one name (#1740). -/
def bracketText (value : P Expr) (type : P Ty) (fuel : Nat) : P String := do
  let st ← get
  expectSym "["
  unless ((← bracketArgs value type fuel).filterMap (·.1)).Nodup do
    fail "a keyword parameter that was already used"
  let some (inner, _) := closedBrackets 0 st.toks | fail "expected `]`"
  pure (spell none (← spelledNames inner))

/-- The word of the language that gives the type of an expression (#1946). -/
def typeOfWord : Name := "type_of"

/-- Whether `x` is the text of `type_of(…)` (`typeOfText`), with whatever
follows it. -/
def isTypeOf (x : Name) : Bool := x.startsWith (typeOfWord ++ "(")

/-- Reads the expressions in the parentheses of `type_of(…)`, up to its `)`. A
type stands there as a value (`typeValue`). -/
def typeOfArgs (value : P Expr) (type : P Ty) : Nat → P (List Expr)
  | 0 => fail "too many arguments"
  | n + 1 => do
    if ← acceptSym ")" then return []
    let st ← get
    let ends := do pure ((← peek).any fun t => t == .sym ")" || t == .sym ",")
    let read : P Expr := do
      let e ← value
      unless ← ends do fail "expected `)`"
      pure e
    let e ← match read.run st with
      | .ok (e, st) => do set st; pure e
      | .error why => match type.run st with
        | .ok (t, st) => do set st; pure (typeValue t)
        | .error _ => throw why
    if ← acceptSym "," then return e :: (← typeOfArgs value type n)
    expectSym ")"
    return [e]

/-- Reads `type_of(…)` from its first word, and gives its text: a type is
named by it until the pass over compile-time code finds the type
(`MojoGrimoire.Comptime.typeOfMeaning`). -/
def typeOfText (value : P Expr) (type : P Ty) (fuel : Nat) : P Name := do
  let _ ← next
  let st ← get
  expectSym "("
  let _ ← typeOfArgs value type fuel
  let some (inner, _) := closedBrackets 0 st.toks | fail "expected `)`"
  pure (typeOfWord ++ spell none inner)

/-- Whether `type_of(` comes next. -/
def atTypeOf : P Bool := do pure ((← peek) == some (.ident typeOfWord) && (← peek2) == some (.sym "("))

/-- Reads the brackets after the name of a type, and the members after it,
such as `.T`, if there are any, and gives their text. -/
def typeSuffix (value : P Expr) (type : P Ty) : Nat → P String
  | 0 => fail "a type too deeply nested"
  | n + 1 => do
    if ← atSym "[" then
      let s ← bracketText value type n
      return s ++ (← typeSuffix value type n)
    if ← acceptSym "." then
      let some (.ident x) ← peek | fail "expected a name"
      let _ ← next
      -- A list of types is what a call gives: `reflect[T].field_types()[0]`.
      let called := (← peek) == some (.sym "(") && (← peek2) == some (.sym ")") && (← peek3) == some (.sym "[")
      if called then
        expectSym "("
        expectSym ")"
      return "." ++ x ++ (if called then "()" else "") ++ (← typeSuffix value type n)
    return ""

/-- Whether a call follows the brackets that the tokens `ts` start with. -/
def called (ts : List Token) : Bool :=
  (closedBrackets 0 ts).any fun (_, rest) => rest.head?.any (·.tok == .sym "(")

/-- Whether an index in brackets that a unit of a text names is next,
`[byte=0:2]` (#1820). -/
def atUnitIndex : P Bool := do
  match (← get).toks with
  | ⟨.sym "[", _⟩ :: ⟨.ident u, _⟩ :: ⟨.sym "=", _⟩ :: _ => pure (["byte", "codepoint", "grapheme"].contains u)
  | _ => pure false

/-- The methods of numbers and vectors that may be told an order of bytes in
brackets, `x.as_bytes[endian=.big]()` (#2079). -/
def byteMethods : List Name := ["as_bytes", "from_bytes"]

/-- The place that the brackets after the place `p` name, when they are
arguments of a declaration with parameters and no index of a value: several
of them, a type that is no value, one with the name of its parameter, or
none before the arguments of a call, `f[](x)`, or those of an operation on
vectors or on variants, `v.slice[4]()` (`vectorParameters`, `laneMoves`, `byteMethods`,
`variantMethods`). The name of a unit, as in
`p.name[byte=0:2]`, is that of an index of a text (#1820). `index` reads an
index. -/
def appliedPlace (index value : P Expr) (type : P Ty) (fuel : Nat) (p : Place) :
    P (Option Place) := do
  let st ← get
  let named (x : Name) (variant := false) : P (Option Name) := do
    if st.locals.contains x || !(← atSym "[") then return none
    let empty := ((st.toks.drop 1).take 2).map (·.tok) == [.sym "]", .sym "("]
    let operation := (variant || x == "repeat" || x == "test_range" || (vectorParameters ++ laneMoves ++ byteMethods).contains x || isSpreadMove x || st.imports.contains "Variant" && (variantMethods.lookup x).isSome ||
      (["StaticTuple", "Index", "IndexList"].any st.imports.contains) && x == "get") && called st.toks
    let ordinary : Bool := !empty && !operation && match index.run { st with toks := st.toks.drop 1 } with
      -- A type is the index of a variant, but not before the arguments of a call. What `alloc` has in
      -- brackets waits for its arguments (`explicitFunction`).
      | .ok (e, st') => (!(e matches .call "$type" _ && called st.toks) || allocationFunctions.contains x && st.imports.contains x) &&
        st'.toks.head?.any fun t => t.tok == .sym "]" || t.tok == .sym ":"
      | .error _ => st.toks[1]?.any fun t => t.tok == .sym "]" || t.tok == .sym ":"
    if ordinary || (← atUnitIndex) then return none
    return some ((← ownName x) ++ (← bracketText value type fuel))
  match p with
  | .var g => return (← named g).map .var
  | .field q m =>
    let variant := m == "__init__" && match q with | .var x => (isVariantName x || isStaticTupleName x) | _ => false
    return (← named m variant).map (.field q)
  | _ => return none

end MojoGrimoire.Parse
