import MojoGrimoire.Core.TextConstants
import MojoGrimoire.Parse.PackSyntax
import MojoGrimoire.Parse.PackedTuple
import MojoGrimoire.Parse.PointerSyntax
import MojoGrimoire.Parse.ViewSyntax
import MojoGrimoire.Parse.Words
import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.AppliedMembers
import MojoGrimoire.Parse.TypeExpression
import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Formal
import MojoGrimoire.Core.TextView

/-!
The types of the concrete syntax.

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

/-- A type argument of `List` or `Array` as the parser reads it: `None`
there is a value where Mojo expects a type, which the compiler rejects. It
is read as `unknown`, which the checker rejects as `invalidType`, as it
did before `None` was a type a variable may have (#183). -/
def typeArgument : Ty → Ty
  | .noneType => .unknown
  | t => t

/-- Reads a type argument with `p`. One that is the type of a view is
outside the model, which does not follow what a view shows through a value
that holds it (#1225), but for the views of a text in a list when `listed`
(#1820), and for the types that a function of the library takes. -/
def heldType (p : P Ty) (listed := false) : P Ty := do
  if let some x ← bareTextView [.sym "]", .sym ","] then return .struct x
  let t ← p
  if t matches .listIter _ (.view _) && !(listed && isTextSpan t) && !(← get).library then fail "a type whose values hold views"
  pure t

/-- Reads `abi("…")` if it is next, and gives its text (#1907), or `abi(.x)`, a
member of `CallingConvention`, which gives `.x`. Any other constant is read with
`value`, where that is given: the compile-time pass finds which one it is. -/
def abiEffect (value : Option (P Expr) := none) : P (Option (String ⊕ Expr)) := do
  unless ← acceptKw "abi" do return none
  unless ← acceptSym "(" do fail "expected '(' after 'abi'"
  let written : P String := do
    let text ← match ← next with
      | .str text => if text.startsWith "." then fail "the text of an `abi`" else pure text
      | .sym "." => pure ("." ++ (← memberName))
      | .ident "CallingConvention" => do expectSym "."; pure ("." ++ (← memberName))
      | _ => fail "an `abi` whose text is not a literal"
    expectSym ")"
    pure text
  match written.run (← get), value with
  | .ok (text, st), _ => do set st; pure (some (.inl text))
  | .error e, none => throw e
  | .error _, some value => do
    let e ← value
    expectSym ")"
    -- A member in parentheses is that member.
    pure (some (match e with
      | .place (.field (.var "CallingConvention") x) => .inl ("." ++ x)
      | e => .inr e))

/-- Reads the effects of a function after its parameters, or with `thin` those
of a function type after its `)`: `raises` and `abi("…")`, and `thin` for a
type, in any order, each at most once. What has the conventions of C cannot be
marked `raises` (#1907). Gives whether a type is `thin` too: one that is not is
a trait (`functionTrait`, #937), and the type of the errors, which `error`
reads after `raises` (#1918). Last comes what `abi` names, when only `value` can read it. -/
def effects (type : Bool) (error : P (Option Ty) := pure none) (value : Option (P Expr) := none) :
    P (Bool × Effect × Option Ty × Option Expr) := do
  let mut thin := false
  let mut raised := none
  let mut raises := false
  let mut abi : Option (String ⊕ Expr) := none
  for _ in [0, 1, 2] do
    -- Only a function type takes a `thin`.
    if ← if type then acceptKw "thin" else pure false then
      if thin then fail "function effect 'thin' was already specified"
      thin := true
    else if ← acceptKw "raises" then
      if raises then fail "function effect 'raises' was already specified"
      raises := true
      raised ← error
    else if let some text ← abiEffect value then
      if abi.isSome then fail "'abi()' effect was already specified"
      abi := some text
  match abi with
  | some (.inr e) => pure (thin, raises, raised, some e)
  | none | some (.inl "Mojo") | some (.inl "mojo") | some (.inl ".mojo") => pure (thin, raises, raised, none)
  | some (.inl "C") | some (.inl "c") | some (.inl ".c") =>
    if raises then fail "'abi(\"C\")' function may not be marked 'raises'"
    pure (thin, .abiC, none, none)
  | some (.inl text) => pure (thin, .abi text, none, none)

/-- The name of the trait of what a call takes as the function type `t` says,
the text of the type (`isFunctionTrait`). -/
def functionTrait : Ty → Name
  | .fn ps r effect =>
    "def(" ++ Print.fnParamsText none ps ++ ")" ++ Print.effectText effect ++ Print.raisedText ps ++
      (if r == .noneType then "" else " -> " ++ Print.tyText r)
  | t => Print.tyText t

/-- A bare type name, before declarations and local bindings are
resolved. A type used as an operand has the same spelling. -/
def namedType : Name → Ty
  | "Int" => .int
  | "Bool" => .bool
  | "String" => .string
  | "None" => .noneType
  | s => ((NumTy.ofName? s).map Ty.num).getD (.struct s)

/-- Reads the `[` that starts the parameters of a type, if it writes them. A
type alone, or with `[_]` or `[...]`, has them from the value of its variable
(`MojoGrimoire.Parse.bareDecl`, #1819): these brackets are given, or none. -/
def writtenParams : P (Option String) := do
  let next5 : List Tok := ((← get).toks.take 5).map (·.tok)
  match next5 with
  | .sym "[" :: .ident "_" :: .sym "]" :: _ => skip "[_]"
  | .sym "[" :: .sym "..." :: .sym "]" :: _ => skip "[...]"
  | .sym "[" :: _ => let _ ← next; pure none
  | _ => pure (some "")
where
  skip (s : String) : P (Option String) := do
    modify fun st => { st with toks := st.toks.drop 3 }
    pure (some s)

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

mutual
/-- Reads a type: a number type, `Bool`, `String`, `None`, `List[T]`, `Array[T, N]` with
`N` a literal, the name of a struct, or a function type
`def(…) thin -> T` (#418), whose result may be a reference, `ref [a.x] T` (#934). An integer literal there is a value where a
type is expected, which the checker rejects (`literalTy`, #1596), and so
is a tuple of types `(A, B)` (`tupleOfTypes`, #1332). `Span[T, o]` is the
type of a view, whose origin it leaves in the parser's state, and `Span[T]`,
which names none, is no type (#1225), and no more is `Pointer[T]` (#1822). The argument reader
distinguishes a subscript on a local name from a type application. A type
that takes other arguments in brackets, and a member of a type, is the type
named by its text (`MojoGrimoire.Parse.bracketText`), whose values `value`
reads. -/
def bareTy (value : P Expr) (argument : Name → P Ty → P Ty) : Nat → P Ty
  | 0 => fail "a type too deeply nested"
  | fuel + 1 => do
    let line ← curLine
    if ← acceptKw "def" then
      unless ← acceptSym "(" do throw ⟨line, "expected '(' for argument list"⟩
      let (ps, _) ← fnParams value argument false none fuel
      let (thin, effect, raised, _) ← effects true do
        -- The type of the errors, when one is written (#1918).
        match ← peek with
        | some (.ident x) =>
          if ["thin", "raises", "where", "if", "else", "for", "and", "or", "in", "is"].contains x || x == "abi" && (← peek2) == some (.sym "(") then pure none
          else some <$> ty value argument fuel
        | _ => pure none
      let ps := raised.elim ps (ps.raising ·)
      let r ← if ← acceptSym "->" then
          withLocals (ps.toList.filterMap (typeParamName? ·.1)) do
            let result := typeOrExpression value (bareTy value argument fuel) (joined := true)
            if !(← acceptKw "ref") then result else
              expectSym "["
              let os ← refPlaces [] fuel
              pure (referenceResult os (← result))
        else pure .noneType
      let t := Ty.fn ps r effect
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
    if ← atTypeOf then
      let x ← typeOfText value (ty value argument fuel) fuel
      return .struct (x ++ (← typeSuffix value (ty value argument fuel) fuel))
    if ← atAppliedType then
      return .struct ((← ownName (← name)) ++ (← typeSuffix value (ty value argument fuel) fuel))
    match ← name with
    | "List" => do
      if let some s ← writtenParams then return .struct ("List" ++ s)
      if ← acceptSym "]" then return appliedTy "List" []
      let t ← argument "List" (heldType (ty value argument fuel) true)
      if ← acceptSym "," then
        let ts ← typeArgs value argument fuel "]"
        return if ts.isEmpty then .list (typeArgument t) else appliedTy "List" (typeArgument t :: ts)
      expectSym "]"
      pure (.list (typeArgument t))
    | "Array" => do
      let st ← get
      if spelledOut 0 st.toks then return .struct ("Array" ++ (← bracketText value (ty value argument fuel) fuel))
      if let some s ← writtenParams then return .struct ("Array" ++ s)
      if ← acceptSym "]" then return appliedTy "Array" []
      let t ← argument "Array" (heldType (ty value argument fuel))
      if ← acceptSym "]" then return appliedTy "Array" [typeArgument t]
      expectSym ","
      if let (some (.int n), some (.sym "]")) := (← peek, ← peek2) then
        let _ ← next
        let _ ← next
        return .array (typeArgument t) n
      if let ⟨.ident "String", _⟩ :: ⟨.sym ".", _⟩ :: ⟨.ident m, _⟩ :: ⟨.sym "]", _⟩ :: toks := (← get).toks then
        if let some n := textNumber? m then
          modify fun st => { st with toks }
          return .array (typeArgument t) n.toNat
      if let (some (.int n), some (.sym ",")) := (← peek, ← peek2) then
        let ts ← typeArgs value argument fuel "]"
        return if ts.length == 1 then .array (typeArgument t) n else appliedTy "Array" (typeArgument t :: ts)
      if (← get).locals.contains "Array" then fail "expected the size of an array"
      set st
      return .struct ("Array" ++ (← bracketText value (ty value argument fuel) fuel))
    | s =>
      if s == "Self" && !(← get).ownOrigins.isEmpty && !(← atSym "[") && !(← atSym ".") then
        return ← selfType (← get).ownStruct
      if let some os := (← get).heldStructs.lookup s then return ← heldType? s os value (ty value argument fuel) fuel
      if let some access := viewName? s then
        if ← acceptSym "[" then
          let access := (← viewMut).getD access
          let t := typeArgument (← heldType (ty value argument fuel))
          unless ← acceptSym "," do
            expectSym "]"
            return appliedTy "Span" [t]
          let named ← if (← get).inHolder || (← atKw "origin_of") then do
              let o ← pointerOrigin fuel
              expectSym "]"
              pure (some o)
            else namedByParam fuel
          if let some (k, o) := named then
            return .listIter t (.held (match access with
              | .inferred => k
              | .changing => .changing
              | .reading => .reading) o)
          let os ← viewOrigin
          expectSym "]"
          modify fun s => { s with viewOrigin := os }
          let access := match os with
            | some ["MutUntrackedOrigin"] => .changing
            | some ["ImmUntrackedOrigin"] => .reading
            | _ => access
          return .listIter t (.view access)
      if s == "__mlir_type" && (← peek) == some (.sym ".") && (← peek2) == some (.ident "index") then
        let _ ← next
        let _ ← next
        return .struct "_MlirIndex"
      if s == "StringSpan" || s == "StringSlice" then return ← textView s fuel
      if let some kind := Check.pointerNames.lookup s then
        if ← acceptSym "[" then
          let kind := match ← viewMut with
            | some .changing => .changing
            | some _ => .reading
            | none => kind
          let (t, p) ← pointerArgs kind (typeArgument <$> ty value argument fuel) fuel
          return p.getD (appliedTy "Pointer" [t])
      if let some t ← foreignPointer? s fuel then return t
      if ← appliesHere s then
        if spelledGenerics.contains s && (← atSym "[") && spelledOut 0 (← get).toks then
          return .struct (s ++ (← bracketText value (ty value argument fuel) fuel))
        if ["StaticTuple", "IndexList", "BitSet"].contains s && (← atSym "[") then
          -- Any other size is an expression.
          match (do let _ ← next; typeArgs value argument fuel "]").run (← get) with
          | .ok (ts, st) => if knownSize s ts then set st; return sizedArguments s ts
          | _ => pure ()
          return .struct (s ++ (← bracketText value (ty value argument fuel) fuel))
        if packedGenerics.contains s then if let some t ← packedTuple s (ty value argument fuel) then return t
        if s == "Atomic" then if ← acceptSym "[" then
          return appliedTy s (← atomicArguments (typeArgument <$> ty value argument fuel) (typeArgs value argument fuel "]"))
        if ← acceptSym "[" then
          return appliedTy s (← insideHolder (["Tuple", "Optional"].contains s) (typeArgs value argument fuel "]"))
      if isSimdName s && (← atSym "[") then
        match (simdArguments s).run (← get) with
        | .ok (v, st) => set st; return v.ty
        | .error _ => pure ()
      if (← atSym "[") || (← atSym ".") then
        return .struct ((← ownName s) ++ (← typeSuffix value (ty value argument fuel) fuel))
      if s == defaultHasher && (← get).imports.contains s then return .struct hasherName
      pure (namedType s)

/-- Reads what stands in a place for a type: a type (`bareTy`), or another
expression (`typeOrExpression`). -/
def ty (value : P Expr) (argument : Name → P Ty → P Ty) : Nat → P Ty
  | 0 => fail "a type too deeply nested"
  | fuel + 1 => typeOrExpression value do
    let t ← bareTy value argument fuel
    unless ← atSym "." do return t
    memberOfType t <$> typeSuffix value (ty value argument fuel) fuel

/-- Reads the arguments of an applied type (`appliedTy`), after its `[` and
up to its `]`, or the types of a tuple, up to its `)`, the symbol `close`:
types separated by commas. -/
def typeArgs (value : P Expr) (argument : Name → P Ty → P Ty) : Nat → String → P (List Ty)
  | 0, _ => fail "a type too deeply nested"
  | fuel + 1, close => do
    if ← acceptSym close then return []
    let t := typeArgument (← heldType (ty value argument fuel))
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
    if (← atSym "*") && (← peek2).any fun t => t == .sym "," || t == .sym ")" then
      let _ ← next
      if star then fail "a second `*` in a parameter list"
      expectSym ","
      if ← atSym ")" then fail "'*' marker is not allowed at end of argument list"
      unless ← atNamed do fail "unnamed argument cannot follow '/' or '*'"
      return ← fnParams value argument true none fuel
    if ← acceptSym "/" then
      if star || before.isNone then fail "a `/` out of place in a parameter list"
      unless ← acceptSym "," do
        expectSym ")"
        return (.nil, true)
      if before.any (·.name == "") && (← atPack false) then fail "unnamed argument cannot follow '/' or '*'"
      let (ps, slash) ← fnParams value argument false before fuel
      if slash then fail "a second `/` in a parameter list"
      return (ps, true)
    let c? ← fnConv
    let c := c?.getD .read
    let pack ← fnPack
    let x ← match ← peek, ← peek2 with
      | some (.sym ":"), _ => do let _ ← next; pure none
      | some (.ident x), some (.sym ":") => do let _ ← next; let _ ← next; pure (some x)
      | _, _ => pure none
    if let some x := x then
      if keywords.contains x || unbindableNames.contains x || x == "_" then
        fail "expected ')' in argument list"
    let t ← ty value argument fuel
    if let some k := pack then
      -- `*xs` and `**k`: only parameters that a name gives follow the first, and none the second.
      if k == .keywords && c? != some .owned then fail "variadic keyword arguments only support the 'var' convention"
      if k == .variadic && star && (x.isSome || before.isNone) then fail "cannot have two '*' markers in the same argument list"
      if ← acceptSym "=" then fail "variadic arguments must not have defaults"
      let p : Formal := ⟨x.getD "", k, none⟩
      let more ← acceptSym ","
      if !more || (← atSym ")") then
        expectSym ")"
        return (.cons p.encode c t .nil, false)
      if k == .keywords then fail "'**' marker must be at end of argument list"
      unless x.isSome || (← atNamed) || (← atPack true) do fail "unnamed argument cannot follow '/' or '*'"
      let (ps, slash) ← withLocals x.toList (fnParams value argument true (some p) fuel)
      return (.cons p.encode c t ps, slash)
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
    let positional := slash || x.isNone && ps.formals.all fun q => q.kind == .positional || q.kind == .keywords && q.name == ""
    let p := if positional && !star then { p with kind := .positional } else p
    pure (.cons p.encode c t ps, slash)
end

end MojoGrimoire.Parse
