import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Core.Tuple

/-!
The names, keywords and types of the concrete syntax.

Every recursive function of the parser takes fuel, which each call spends, so parsing is
total; a run that spends it all reports a program too deeply nested to
parse. Fuel of a few times the number of tokens is always enough, since
each call either reads a token or descends a fixed number of levels.

A type left for inference is written `unknown`, which is no Mojo type, so
the placeholder cannot be confused with a type the program declares, such
as `None` (#131). Inference replaces it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The keywords of the statements `break` and `continue`, which the parser
reads as the statement `loopExit` (#276). -/
def loopExits : List String := Core.Name.loopExits

/-- The words that Mojo reserves beyond `Core.Name.keywords`: those of
other statements and expressions, and those it keeps for later. None of
them can name a variable, a parameter, a field, a function or a struct,
or stand where a type or a name is read (#929). `alias` is not among
them. -/
def reservedWords : List String :=
  ["as", "assert", "async", "await", "case", "class", "comptime", "del", "except",
   "finally", "for", "from", "global", "import", "in", "is", "lambda", "match", "nonlocal",
   "raise", "trait", "try", "with", "yield", "__enum", "__extension", "__match",
   "__mlir_region"]

/-- The keywords, which are not names. -/
def keywords : List String := Core.Name.keywords ++ reservedWords

/-- The keywords that start an expression or a pattern of their own,
outside the subset, where a name or a type is read: a syntax error at the
token after the keyword, which may stand on a later line, inside
brackets. -/
def expressionKeywords : List String := ["async", "await", "comptime", "not", "ref", "var"]

/-- The names of the prelude's values that no declaration may bind,
though an expression may use them, and `None` is also a type (#921). -/
def unbindableNames : List String := ["None", "__is_run_in_comptime_interpreter"]

/-- Reads a name where the compiler also takes every keyword, since it reads
it with `allowKeyword`: a method's name in a struct, and the name of a field
or a method after `.` (#268, #278). -/
def memberName : P Name := do
  let some (.ident x) ← peek | fail "expected a name"
  let _ ← next
  pure x

/-- Reads a name, or fails at a keyword: at the token after it for one
that starts an expression, and at its own line otherwise. -/
def name : P Name := do
  if let some (.ident x) ← peek then
    if expressionKeywords.contains x then
      let _ ← next
      fail s!"`{x}` is a keyword"
    if keywords.contains x then fail s!"`{x}` is a keyword"
  memberName

/-- Reads the name that a declaration binds: of a variable, a parameter,
a field, a function or a struct, or fails at the line of a keyword. -/
def bindingName : P Name := do
  if let some (.ident x) ← peek then
    if unbindableNames.contains x then fail s!"`{x}` cannot be the name of a declaration"
    if keywords.contains x then fail s!"`{x}` is a keyword"
  memberName

/-- Fails on `fn`, which the compiler removed and fails to parse (#434). -/
def fnRemoved {α : Type} : P α := fail "`fn` has been removed; use `def` instead"

/-- Reads the name of a `var` or `ref` declaration, which the compiler reads
as an expression, where `fn` is removed. -/
def declName : P Name := do
  if ← atKw "fn" then fnRemoved else bindingName

/-- Reads a name where a declaration cannot use the discard pattern.
Local declarations may discard, and methods take any member name. -/
def nonDiscardName : P Name := do
  if ← atKw "_" then fail "expected a name"
  bindingName

/-- A type argument of `List` or `Array` as the parser reads it: `None`
there is a value where Mojo expects a type, which the compiler rejects. It
is read as `unknown`, which the checker rejects as `invalidType`, as it
did before `None` was a type a variable may have (#183). -/
def typeArgument : Ty → Ty
  | .noneType => .unknown
  | t => t

/-- Reads the convention of a parameter of a function type, if one is
next: `mut`, `var` or `imm`. As in a declaration, `read` is an error. The
model reads no other convention there: `ref` makes the type parametric,
and the compiler rejects `out` beside a result and `deinit` (#418). -/
def fnConv : P (Option Conv) := do
  match ← peek with
  | some (.ident "read") => fail "`read` was removed; use `imm`"
  | some (.ident "imm") => let _ ← next; pure (some .read)
  | some (.ident "mut") => let _ ← next; pure (some .mutable)
  | some (.ident "var") => let _ ← next; pure (some .owned)
  | some (.ident k) =>
    if ["ref", "out", "deinit"].contains k then fail s!"a function type with a `{k}` parameter"
    else pure none
  | _ => pure none

/-- Reads the effects of a function type after its `)`, `thin` and
`raises` in either order, each at most once, and gives whether it raises.
A function type that is not `thin` is a closure's trait, which the model
does not read (#418). -/
def fnEffects : P Bool := do
  let mut thin := false
  let mut raises := false
  for _ in [0, 1] do
    if ← acceptKw "thin" then
      if thin then fail "function effect 'thin' was already specified"
      thin := true
    else if ← acceptKw "raises" then
      if raises then fail "function effect 'raises' was already specified"
      raises := true
  unless thin do fail "a function type that is not `thin`"
  pure raises

/-- The generic types that the parser reads applied to type arguments
(`appliedTy`), beside `List` and `Array`. -/
def appliedGenerics : List Name := ["Tuple", "Optional"]

/-- Whether `s` is such a type where the parser stands: also one of
`libraryGenerics` in the library's own text. -/
def appliesHere (s : Name) : P Bool := do
  pure (appliedGenerics.contains s || ((← get).library && libraryGenerics.contains s))

/-- A bare type name, before declarations and local bindings are
resolved. A type used as an operand has the same spelling. -/
def namedType : Name → Ty
  | "Int" => .int
  | "Bool" => .bool
  | "String" => .string
  | "None" => .noneType
  | s => ((NumTy.ofName? s).map Ty.num).getD (.struct s)

mutual
/-- Reads a type: a number type, `Bool`, `String`, `None`, `List[T]`, `Array[T, N]` with
`N` a literal, the name of a struct, or a function type
`def(…) thin -> T` (#418). An integer literal there is a value where a
type is expected, which the checker rejects (`literalTy`, #1596), and so
is a tuple of types `(A, B)` (`tupleOfTypes`, #1332). The argument reader
distinguishes a subscript on a local name from a type application. A type
that takes other arguments in brackets, and a member of a type, is the type
named by its text (`MojoGrimoire.Parse.bracketText`), whose values `value`
reads. -/
def ty (value : P Expr) (argument : Name → P Ty → P Ty) : Nat → P Ty
  | 0 => fail "a type too deeply nested"
  | fuel + 1 => do
    let line ← curLine
    if ← acceptKw "def" then
      unless ← acceptSym "(" do throw ⟨line, "expected '(' for argument list"⟩
      let ps ← fnParams value argument fuel
      let raises ← fnEffects
      let r ← if ← acceptSym "->" then
          withLocals (ps.toList.filterMap (·.1)) (ty value argument fuel)
        else pure .noneType
      return .fn ps r raises
    if let some (.int n) ← peek then
      let _ ← next
      return literalTy n
    if ← acceptSym "(" then return appliedTy tupleOfTypes (← typeArgs value argument fuel ")")
    match ← name with
    | "List" => do
      expectSym "["
      let t ← argument "List" (ty value argument fuel)
      expectSym "]"
      pure (.list (typeArgument t))
    | "Array" => do
      let st ← get
      expectSym "["
      let t ← argument "Array" (ty value argument fuel)
      expectSym ","
      if let (some (.int n), some (.sym "]")) := (← peek, ← peek2) then
        let _ ← next
        let _ ← next
        return .array (typeArgument t) n
      if (← get).locals.contains "Array" then fail "expected the size of an array"
      set st
      return .struct ("Array" ++ (← bracketText value (ty value argument fuel) fuel))
    | s =>
      if ← appliesHere s then
        if ← acceptSym "[" then return appliedTy s (← typeArgs value argument fuel "]")
      if isSimdName s && (← atSym "[") then return .num (← simdArguments s)
      if (← atSym "[") || (← atSym ".") then
        return .struct (s ++ (← typeSuffix value (ty value argument fuel) fuel))
      pure (namedType s)

/-- Reads the arguments of an applied type (`appliedTy`), after its `[` and
up to its `]`, or the types of a tuple, up to its `)`, the symbol `close`:
types separated by commas. -/
def typeArgs (value : P Expr) (argument : Name → P Ty → P Ty) : Nat → String → P (List Ty)
  | 0, _ => fail "a type too deeply nested"
  | fuel + 1, close => do
    if ← acceptSym close then return []
    let t := typeArgument (← ty value argument fuel)
    if ← acceptSym "," then return t :: (← typeArgs value argument fuel close)
    expectSym close
    return [t]

/-- Reads the parameters of a function type, after its `(` and up to its
`)`: each a type, optionally preceded by `:` or `x:`, after any convention. -/
def fnParams (value : P Expr) (argument : Name → P Ty → P Ty) : Nat → P FnParams
  | 0 => fail "a type too deeply nested"
  | fuel + 1 => do
    if ← acceptSym ")" then return .nil
    let c := (← fnConv).getD .read
    let x ← match ← peek, ← peek2 with
      | some (.sym ":"), _ => do let _ ← next; pure none
      | some (.ident x), some (.sym ":") => do let _ ← next; let _ ← next; pure (some x)
      | _, _ => pure none
    if let some x := x then
      if keywords.contains x || unbindableNames.contains x || x == "_" then
        fail "expected ')' in argument list"
    let t ← ty value argument fuel
    if ← acceptSym "," then pure (.cons x c t (← withLocals x.toList (fnParams value argument fuel))) else
      expectSym ")"
      pure (.cons x c t .nil)
end

end MojoGrimoire.Parse
