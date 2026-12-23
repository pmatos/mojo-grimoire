import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Formal
import MojoGrimoire.Core.TextView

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

/-- The keywords that start an expression or a pattern of their own,
outside the subset, where a name or a type is read: a syntax error at the
token after the keyword, which may stand on a later line, inside
brackets. -/
def expressionKeywords : List String := ["async", "await", "comptime", "not", "ref", "var"]

/-- The names of the prelude's values that no declaration may bind,
though an expression may use them, and `None` is also a type (#921). -/
def unbindableNames : List String := ["None", "__is_run_in_comptime_interpreter"]

/-- The names that stand only before a `(`, which no declaration may bind. -/
def appliedNames : List String := ["type_of", "origin_of", "conforms_to"]

/-- Reads a word as it stands, a keyword too. -/
def word : P Name := do
  let some (.ident x) ← peek | failMissing "expected a name"
  let _ ← next
  pure x

/-- Reads a name where the compiler also takes every keyword, since it reads
it with `allowKeyword`: a method's name in a struct, and the name of a field
or a method after `.` (#268, #278). A reserved word there is the name that
backticks give elsewhere (`quotedName`). -/
def memberName : P Name := do
  let x ← word
  pure (if reservedNames.contains x then quotedName x else x)

/-- Reads a name, or fails at a keyword: at the token after it for one
that starts an expression, and at its own line otherwise. -/
def name : P Name := do
  if let some (.ident x) ← peek then
    if expressionKeywords.contains x then
      let _ ← next
      fail s!"`{x}` is a keyword"
    if keywords.contains x then fail s!"`{x}` is a keyword"
    if appliedNames.contains x && (← peek2) != some (.sym "(") then
      let _ ← next
      fail "expected '('"
  else fail "expected a name"
  word

/-- Reads the name that a declaration binds: of a variable, a parameter,
a field, a function or a struct, or fails at the line of a keyword. -/
def bindingName : P Name := do
  if let some (.ident x) ← peek then
    if unbindableNames.contains x || appliedNames.contains x then failMissing s!"`{x}` cannot be the name of a declaration"
    if keywords.contains x then failMissing s!"`{x}` is a keyword"
  word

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

/-- Reads the name of the type of a view of a text with no origin in brackets,
if one is next with one of `ends` after it: as the type of the parts of a value,
of a field or of a variable without a first value, it is no whole type (#1820). -/
def bareTextView (ends : List Tok) : P (Option Name) := do
  match (← get).toks with
  | ⟨.ident x, _⟩ :: ⟨t, _⟩ :: _ =>
    if ["StringSpan", "StringSlice"].contains x && ends.contains t then
      let _ ← next
      return some x
    return none
  | _ => return none

/-- Reads a type argument with `p`. One that is the type of a view is
outside the model, which does not follow what a view shows through a value
that holds it (#1225). -/
def heldType (p : P Ty) : P Ty := do
  if let some x ← bareTextView [.sym "]", .sym ","] then return .struct x
  let t ← p
  if t matches .listIter _ (.view _) then fail "a type whose values hold views"
  pure t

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
`raises` in either order, each at most once, and gives whether it is `thin`
and whether it raises. A function type that is not `thin` is a trait
(`functionTrait`, #937). -/
def fnEffects : P (Bool × Bool) := do
  let mut thin := false
  let mut raises := false
  for _ in [0, 1] do
    if ← acceptKw "thin" then
      if thin then fail "function effect 'thin' was already specified"
      thin := true
    else if ← acceptKw "raises" then
      if raises then fail "function effect 'raises' was already specified"
      raises := true
  pure (thin, raises)

/-- The name of the trait of what a call takes as the function type `t` says,
the text of the type (`isFunctionTrait`). -/
def functionTrait : Ty → Name
  | .fn ps r raises =>
    "def(" ++ Print.fnParamsText none ps ++ ")" ++ (if raises then " raises" else "") ++
      (if r == .noneType then "" else " -> " ++ Print.tyText r)
  | t => Print.tyText t

/-- The generic types that the parser reads applied to type arguments
(`appliedTy`), beside `List` and `Array`. -/
def appliedGenerics : List Name := ["Tuple", "Optional", "Dict"]

/-- Whether `s` is such a type where the parser stands: also one of
`libraryGenerics` in the library's own text. -/
def appliesHere (s : Name) : P Bool := do
  let st ← get
  pure (appliedGenerics.contains s || (importedGenerics.contains s && st.imports.contains s) ||
    (st.library && (libraryArity s).isSome))

/-- A bare type name, before declarations and local bindings are
resolved. A type used as an operand has the same spelling. -/
def namedType : Name → Ty
  | "Int" => .int
  | "Bool" => .bool
  | "String" => .string
  | "None" => .noneType
  | s => ((NumTy.ofName? s).map Ty.num).getD (.struct s)

/-- What the name `s` of a type of views says that they may do to their
elements, when it is one: `MutSpan` and `ImmSpan` are `Span` with its `mut`
given (#1225). -/
def viewName? : Name → Option ViewAccess
  | "Span" => some .inferred
  | "MutSpan" => some .changing
  | "ImmSpan" => some .reading
  | _ => none

/-- Reads `mut=True,` or `mut=False,` at the start of the arguments of the
type of a view, if it is there. -/
def viewMut : P (Option ViewAccess) := do
  unless (← atKw "mut") && (← peek2) == some (.sym "=") do return none
  let _ ← next
  let _ ← next
  let access ← if ← acceptKw "True" then pure ViewAccess.changing
    else if ← acceptKw "False" then pure .reading
    else fail "a `mut` that is no constant"
  expectSym ","
  return some access

/-- Reads the rest of a place in an origin, its fields and its elements at
constant indices, which the origin of the whole stands for. -/
def originPath : Nat → P Unit
  | 0 => fail "an origin too long"
  | fuel + 1 => do
    if ← acceptSym "." then
      let _ ← memberName
      originPath fuel
    else if ← acceptSym "[" then
      let .int _ ← next | fail "an origin with an index that is no constant"
      expectSym "]"
      originPath fuel

/-- Reads the places of `origin_of(…)`, after its `(` and up to its `)`,
each as the name that it starts from. The origin of a whole variable is not
the origin of its elements, which a view of it has. -/
def originPlaces : Nat → P (List Name)
  | 0 => fail "an origin too long"
  | fuel + 1 => do
    let x ← name
    unless (← atSym ".") || (← atSym "[") do fail "a view with the origin of a whole variable"
    originPath fuel
    if ← acceptSym "," then return x :: (← originPlaces fuel)
    expectSym ")"
    return [x]

/-- Reads the origin of the type of a view: `_`, which leaves it to the
value, `origin_of(…)`, or the origin of another view, `s.origin`. -/
def viewOrigin (fuel : Nat) : P (Option (List Name)) := do
  if ← acceptKw "_" then return none
  let x ← name
  if x == "origin_of" then
    expectSym "("
    return some (← originPlaces fuel)
  expectSym "."
  unless ← acceptKw "origin" do fail "an origin that is no place's"
  return some [x]

/-- Reads the default value of a parameter of the type `t` in a function
type, one that a type can hold (`defaultText?`). -/
def fnDefault (t : Ty) : P Expr := do
  let negative ← acceptSym "-"
  let value : Option Expr := match ← next with
    | .int n => if negative && t == .int then some (.unary .neg (.int n))
      else if !negative && t.isNum then some (.int n) else none
    | .ident "True" => if !negative && t == .bool then some (.bool true) else none
    | .ident "False" => if !negative && t == .bool then some (.bool false) else none
    | _ => none
  if let some e := value then return e
  fail "a default value of a function type other than an integer or a Boolean literal"

/-- Reads the rest of the type of a view of a text that `x` names,
`StringSpan[o]`: its origin, which is left to the value when it is not
written. The origin of what never dies makes it `StaticString` (#1820). The
old name `StringSlice` stays a name, one that no program can write, until the
declarations are known. -/
def textView (x : Name) (fuel : Nat) : P Ty := do
  unless ← acceptSym "[" do return if x == "StringSlice" then .struct "StringSlice[]" else textSpan
  let _ ← viewMut
  if let some (.ident x) ← peek then
    if ["ImmStaticOrigin", "StaticConstantOrigin"].contains x && (← peek2) == some (.sym "]") then
      let _ ← next
      let _ ← next
      return .struct "StaticString"
  let os ← viewOrigin fuel
  expectSym "]"
  modify fun s => { s with viewOrigin := os }
  return textSpan

mutual
/-- Reads a type: a number type, `Bool`, `String`, `None`, `List[T]`, `Array[T, N]` with
`N` a literal, the name of a struct, or a function type
`def(…) thin -> T` (#418). An integer literal there is a value where a
type is expected, which the checker rejects (`literalTy`, #1596), and so
is a tuple of types `(A, B)` (`tupleOfTypes`, #1332). `Span[T, o]` is the
type of a view, whose origin it leaves in the parser's state, and `Span[T]`,
which names none, is no type (#1225). The argument reader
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
      let (ps, _) ← fnParams value argument false none fuel
      let (thin, raises) ← fnEffects
      let r ← if ← acceptSym "->" then
          withLocals (ps.toList.filterMap (typeParamName? ·.1)) (ty value argument fuel)
        else pure .noneType
      let t := Ty.fn ps r raises
      return if thin then t else .struct (functionTrait t)
    if let some (.int n) ← peek then
      let _ ← next
      return literalTy n
    if ← acceptSym "(" then
      -- Parentheses around one type group it; those with a comma hold a tuple.
      let st ← get
      if let some t ← (do
          if ← atSym ")" then return none
          let t ← ty value argument fuel
          if ← acceptSym ")" then return some t else return none) then return t
      set st
      return appliedTy tupleOfTypes (← typeArgs value argument fuel ")")
    match ← name with
    | "type_of" => do
      let st ← get
      expectSym "("
      let _ ← value
      let comma ← acceptSym ","
      expectSym ")"
      let some (inner, _) := closedBrackets 0 st.toks | fail "expected `)`"
      let inner := if comma then inner.dropLast.dropLast ++ [.sym ")"] else inner
      pure (.struct ("type_of" ++ spell none inner))
    | "List" => do
      expectSym "["
      let t ← argument "List" (heldType (ty value argument fuel))
      let _ ← acceptSym ","
      expectSym "]"
      pure (.list (typeArgument t))
    | "Array" => do
      let st ← get
      expectSym "["
      let t ← argument "Array" (heldType (ty value argument fuel))
      expectSym ","
      if let (some (.int n), some (.sym "]")) := (← peek, ← peek2) then
        let _ ← next
        let _ ← next
        return .array (typeArgument t) n
      if (← get).locals.contains "Array" then fail "expected the size of an array"
      set st
      return .struct ("Array" ++ (← bracketText value (ty value argument fuel) fuel))
    | s =>
      if let some access := viewName? s then
        if ← acceptSym "[" then
          let access := (← viewMut).getD access
          let t := typeArgument (← heldType (ty value argument fuel))
          unless ← acceptSym "," do
            expectSym "]"
            return appliedTy "Span" [t]
          let os ← viewOrigin fuel
          expectSym "]"
          modify fun s => { s with viewOrigin := os }
          return .listIter t (.view access)
      if s == "StringSpan" || s == "StringSlice" then return ← textView s fuel
      if ← appliesHere s then
        if ← acceptSym "[" then return appliedTy s (← typeArgs value argument fuel "]")
      if isSimdName s && (← atSym "[") then return (← simdArguments s).ty
      if (← atSym "[") || (← atSym ".") then
        return .struct ((← ownName s) ++ (← typeSuffix value (ty value argument fuel) fuel))
      pure (namedType s)

/-- Reads the arguments of an applied type (`appliedTy`), after its `[` and
up to its `]`, or the types of a tuple, up to its `)`, the symbol `close`:
types separated by commas. -/
def typeArgs (value : P Expr) (argument : Name → P Ty → P Ty) : Nat → String → P (List Ty)
  | 0, _ => fail "a type too deeply nested"
  | fuel + 1, close => do
    if ← acceptSym close then return []
    let t := typeArgument (← heldType (ty value argument fuel))
    if let .struct s := t then
      if s.startsWith "type_of(" then fail "outside the subset: `type_of` in a type with arguments"
    if ← acceptSym "," then return t :: (← typeArgs value argument fuel close)
    expectSym close
    return [t]

/-- Reads the parameters of a function type, after its `(` and up to its
`)`: each a type, optionally preceded by `:` or `x:`, after any convention,
and maybe with a default value. `star` says whether a `*` stands before them,
and `before` which parameter does, if any. Gives also whether a `/` stands
among them, which makes the parameters before it positional-only (#1740). -/
def fnParams (value : P Expr) (argument : Name → P Ty → P Ty) (star : Bool) (before : Option Formal) :
    Nat → P (FnParams × Bool)
  | 0 => fail "a type too deeply nested"
  | fuel + 1 => do
    if ← acceptSym ")" then return (.nil, false)
    if ← acceptSym "*" then
      if star then fail "a second `*` in a parameter list"
      expectSym ","
      if ← atSym ")" then fail "'*' marker is not allowed at end of argument list"
      return ← fnParams value argument true none fuel
    if ← acceptSym "/" then
      if star || before.isNone then fail "a `/` out of place in a parameter list"
      unless ← acceptSym "," do
        expectSym ")"
        return (.nil, true)
      let (ps, slash) ← fnParams value argument false before fuel
      if slash then fail "a second `/` in a parameter list"
      return (ps, true)
    let c := (← fnConv).getD .read
    let x ← match ← peek, ← peek2 with
      | some (.sym ":"), _ => do let _ ← next; pure none
      | some (.ident x), some (.sym ":") => do let _ ← next; let _ ← next; pure (some x)
      | _, _ => pure none
    if let some x := x then
      if keywords.contains x || unbindableNames.contains x || x == "_" then
        fail "expected ')' in argument list"
    let t ← ty value argument fuel
    let default ← if ← acceptSym "=" then some <$> fnDefault t else pure none
    if default.isNone && !star && before.any (·.default.isSome) then
      fail "a parameter without a default value after one with it"
    let p : Formal := ⟨x.getD "", if star then .keyword else .regular, default⟩
    let (ps, slash) ← if ← acceptSym "," then
        withLocals x.toList (fnParams value argument star (some p) fuel)
      else
        expectSym ")"
        pure (.nil, false)
    -- One with no name takes its argument by position, if no other follows.
    let positional := slash || x.isNone && ps.formals.all (·.kind == .positional)
    let p := if positional && !star then { p with kind := .positional } else p
    pure (.cons p.encode c t ps, slash)
end

end MojoGrimoire.Parse
