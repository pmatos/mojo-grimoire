import MojoGrimoire.Parse.Parser
import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.Slices
import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Parse.RefCalls
import MojoGrimoire.Parse.Continuation
import MojoGrimoire.Core.Conditional
import MojoGrimoire.Parse.ArgNames

/-!
The parsing of expressions, with Mojo's precedence, loosest first: `if` … `else`, `or`,
`and`, `not`, comparisons, `|`, `^`, `&`, shifts, `+` and `-`, `*`, `/`, `//`
and `%`, unary `-`, `+` and `~`, `**` (`MojoGrimoire.Parse.binaryLevels`), and
then the postfix forms of a primary expression.

A field, an index or a transfer after a call reads the location that the
call names (`MojoGrimoire.Parse.callPlace`, #83).

A postfix chain starts from a primary expression. From a name, it stays a
place while it reads fields and indices; `x^`, `x.copy()`, a method call
`x.m(…)`, a slice `x[a:b:c]` and a call `f(…)` make it an expression. A call of another term, such as `xs[0](…)` or `g()(…)`, calls
its value (`callValue`, #418). `x^` followed by `.`
stays a place, `transferred x`, whose fields and methods the chain goes on
to read: the compiler reads `x^.f` as the field `f` of `x`, which it
borrows, and `x^.m(…)` as a call on `x` that takes it only for a method
whose `self` is `var`. The type of a literal `[…]` is left for
inference, and `List[T]()` is an empty list of `T`, where `T` is a type
argument (`typeArgument`), so `List[None]` is not a list of `None`. `List[T](e₁, …, eₙ)`
is read as a call of `List`'s initializer, which the checker
accepts only for one argument, a list or an array of `T` that it copies
(#103), or an integer range when `T` is `Int` (#121, #239).

`List.a` without `[…]` is read as a field of the name `List` when the model
gives the compiler's error for it (`atListField`, #1039): for a name `a` that
`List` lacks, and for a member of `List` that is assigned to. Any other use
of the prelude type without `[…]` is a syntax error. A local variable named
`List` follows the ordinary rules for variables (#232).

`^` after a term is binary XOR when the next token of the logical line can
start an expression and is not `.`, and a transfer otherwise.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What a postfix chain has read so far: a place, or an expression. -/
inductive Term where
  | place (p : Place)
  | expr (e : Expr)

/-- The expression a term stands for: a place used as a value. -/
def Term.toExpr : Term → Expr
  | .place p => .place p
  | .expr e => e

/-- The place a postfix form reads from the term `t`: a place itself, or
the location that a call names, at the point of use. The result of an
operator is such a value only before a `member` (#238). Any other value
is `message`. -/
def Term.asPlace (message : String) (member := false) : Term → P Place
  | .place p => pure p
  | .expr e@(.call ..) | .expr e@(.method ..) | .expr e@(.copy ..) | .expr e@(.str _) => callPlace e
  | .expr e@(.binary ..) => if member then callPlace e else fail message
  | .expr _ => fail message

/-- The compiler's keywords that cannot start an expression: those of
`TokenKinds.def` that `isPrimaryExprStart` (`ParserExprs.cpp`) leaves out.
Every other name can. -/
def nonOperandKeywords : List String :=
  ["and", "as", "assert", "break", "case", "class", "continue", "del", "elif", "else",
   "except", "finally", "for", "from", "global", "if", "import", "in", "is", "match",
   "nonlocal", "or", "pass", "raise", "return", "struct", "trait", "try", "while", "with",
   "yield", "__extension", "__mlir_region", "__match", "__enum"]

/-- Whether the token `t` can start an expression, by the compiler's
`isPrimaryExprStart`, less `.`. Of its symbols, the lexer reads only these. -/
def startsOperand : Tok → Bool
  | .int _ | .float _ | .str _ => true
  | .ident x => !nonOperandKeywords.contains x
  | .sym s => ["+", "-", "~", "*", "(", "[", "=="].contains s
  | .lineSemi _ | .newline | .indent _ | .dedent => false

/-- Whether, after the name `List`, a field of it is next that the model
reads: a name that `List` lacks, or a member of `List` that an assignment,
augmented or not, follows. -/
def atListField : P Bool := do
  match ← peek, ← peek2 with
  | some (.sym "."), some (.ident a) =>
    if !Check.listAttributes.contains a then pure true
    else
      let assigned := match ← peek3 with
        | some (.sym s) => s == "=" || (augOps.lookup s).isSome
        | _ => false
      pure (Check.listImmutableMembers.contains a && assigned)
  | _, _ => pure false

/-- After the first string literal of an expression, join the decoded
text of every adjacent literal (#1205). A docstring must still be a
single token, so only a primary expression reads a run. -/
def stringRest (s : String) : List Token → String × List Token
  | ⟨.str t, _⟩ :: rest => stringRest (s ++ t) rest
  | toks => (s, toks)

/-- The arithmetic tokens that may form an index in place of a type
argument. Leave brackets for nested applications of `List` and `Array`. -/
def indexWord : Tok → Option String
  | .int k => some (toString k)
  | .ident x =>
    if x == "True" || x == "False" || !keywords.contains x then some x else none
  | .sym s =>
    if s == "(" || s == ")" || (addOps.lookup s).isSome || (mulOps.lookup s).isSome then
      some s
    else none
  | _ => none

/-- Collect a candidate index and its spelling together, stopping at
the first token outside the arithmetic grammar. -/
def indexPrefix (rev : List Token) (text : String) : List Token → List Token × String × List Token
  | [] => (rev.reverse, text, [])
  | t :: ts =>
    match indexWord t.tok with
    | some word => indexPrefix (t :: rev) (text ++ word) ts
    | none => (rev.reverse, text, t :: ts)

/-- Scalar arithmetic only. A call such as `f(1)` can also be written
with these tokens but has a different form. -/
def scalarIndex : Expr → Bool
  | .int _ | .num _ | .bool _ | .place (.var _) => true
  | .unary .neg a => scalarIndex a
  | .binary op a b => op.arith.isSome && scalarIndex a && scalarIndex b
  | _ => false

/-- An index spelling that no struct may have, distinct also from
internal names containing `$`. Bare names still use ordinary lookup. -/
def indexSpelling (s : Name) : Bool :=
  s == "True" || s == "False" || (!s.isEmpty && !s.contains '$' && !Core.Name.isIdentifier s)

/-- In an annotation a local collection name may take a value index
(#1522). The ordinary arithmetic grammar checks the operand. Keep its
spelling in the raw name slot for printing and later resolution against
the receiver type. Leave all other arguments to the type grammar. -/
def collectionArgument (arith : P Expr) (x : Name) (readType : P Ty) : P Ty := do
  let st ← get
  unless st.locals.contains x do return ← readType
  let (words, s, rest) := indexPrefix [] "" st.toks
  unless rest.head?.any (fun t => t.tok == .sym "]" || t.tok == .sym ",") do return ← readType
  -- As an index, a local named List or Array can stand alone.
  -- Reading it as a type would demand brackets of its own.
  let localCollection := (s == "List" || s == "Array") && st.locals.contains s
  unless indexSpelling s || localCollection do return ← readType
  let .ok (e, tail) := arith.run { st with toks := words } | return ← readType
  unless tail.toks.isEmpty && scalarIndex e do return ← readType
  set { st with toks := rest }
  pure (.struct s)

/-- A subscript such as `List[i]` on a local variable, even when followed
by a call, is an ordinary expression. Inference resolves type-shaped
forms such as `List[T]` and `Array[T, n]` by receiver type (#232).
Keep the written type on the index, so the resulting place can be
assigned, called or subscripted again. -/
def collectionApplication (readType : P Ty) (x : Name) : P (Option Ty) := do
  let st ← get
  unless st.locals.contains x do return none
  -- A local List takes one ordinary index. Only try the type grammar
  -- for a possible type name, type application or function type.
  if x == "List" then
    let _ :: _ :: ⟨.ident y, _⟩ :: t :: _ := st.toks | return none
    if st.locals.contains y then return none
    unless y == "def" || (!keywords.contains y && (t.tok == .sym "]" || t.tok == .sym "[")) do
      return none
  let .ok (t, rest) := readType.run st | return none
  -- The type argument in List[None]() differs from the value in List[None].
  if let .list .unknown := t then
    unless rest.toks.head?.any (·.tok == .sym "(") do return none
  set rest
  return some t

mutual
/-- Reads an expression. -/
def expr (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    condRest n (← orRest n (← andExpr n))

/-- Reads the rest of the conditional `a if c else b` (#1753). -/
def condRest (fuel : Nat) (a : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    unless ← acceptTernaryIf do return a
    let c ← orRest n (← andExpr n)
    expectTernaryElse
    pure (.call condCall [c, a, ← expr n])

/-- Reads the rest of a chain of `or`. -/
def orRest (fuel : Nat) (a : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    if ← acceptKw "or" then
      orRest n (.binary .or a (← andExpr n))
    else pure a

/-- Reads a chain of `and`. -/
def andExpr (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    let a ← notExpr n
    andRest n a

/-- Reads the rest of a chain of `and`. -/
def andRest (fuel : Nat) (a : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    if ← acceptKw "and" then
      andRest n (.binary .and a (← notExpr n))
    else pure a

/-- Reads `not e`, or a comparison. -/
def notExpr (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    if ← acceptKw "not" then
      let a ← notExpr n
      pure (.unary .not a)
    else
      let a ← arith n binaryLevels
      if let some f ← acceptIs then return .call f [a, ← arith n binaryLevels]
      match ← acceptOp compOps with
      | some op =>
        let b ← arith n binaryLevels
        pure (.binary op a b)
      | none => pure a

/-- Reads an expression of the operators of `levels`, loosest first, or
that bind tighter. -/
def arith (fuel : Nat) (levels : List OpLevel) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => match levels with
    | [] => unaryExpr n
    | ops :: tighter => do arithRest n ops tighter (← arith n tighter)

/-- Reads the rest of a chain of the operators `ops`, whose operands are of
the levels `tighter`. -/
def arithRest (fuel : Nat) (ops : OpLevel) (tighter : List OpLevel) (a : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    match ← acceptOp ops with
    | some op => arithRest n ops tighter (.binary op a (← arith n tighter))
    | none => pure a

/-- Reads `-e`, `+e`, `~e`, or a postfix chain and its power. A negated
integer literal is a negative literal. -/
def unaryExpr (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    if ← acceptSym "-" then
      match ← unaryExpr n with
      | .int k => pure (.int (-k))
      | e => pure (.unary .neg e)
    else if ← acceptSym "~" then .unary .invert <$> unaryExpr n
    else if ← acceptSym "+" then .unary .pos <$> unaryExpr n
    else powRest n (← chain n).toExpr

/-- Reads the exponent of the postfix chain `a`, if `**` is next. -/
def powRest (fuel : Nat) (a : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    if (← acceptOp powOps).isSome then .binary .pow a <$> unaryExpr n else pure a

/-- Reads a primary expression and its postfix forms. -/
def chain (fuel : Nat) : P Term :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    trailers n (← primary n)

/-- Reads the postfix forms after the term `t` in source order. The method
`x.cast[DType.int8]()` is the conversion `Int8(x)` (#1028). A name
indexed by more than one expression and called is a call of an instance
of a generic function with its type arguments written (`instanceName`,
#1333); with one, it stays an index until the generic functions are
known (`MojoGrimoire.Parse.explicitCalls`). -/
def trailers (fuel : Nat) (t : Term) : P Term :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    if ← atSym "." then
      -- A missing member name is reported at the dot, even across a line break.
      let some (.ident _) ← peek2 | fail "expected a name"
      let _ ← next
      let f ← memberName
      if f == "cast" && (← atSym "[") && (← peek2) == some (.ident "DType") then
        let u ← simdArguments "Scalar"
        expectSym "("
        expectSym ")"
        return ← trailers n (.expr (.call u.simdName [t.toExpr]))
      let p ← t.asPlace "a field or method of a value that is not a place" (member := true)
      if ← acceptSym "(" then
        let args ← argList n
        if f == "copy" && args.isEmpty then trailers n (.expr (.copy p))
        else trailers n (.expr (.method p f args))
      else
        trailers n (.place (.field p f))
    else if ← acceptSym "[" then
      let p ← t.asPlace "an index into a value that is not a place"
      let start ← sliceBound n [":", "]"]
      if ← acceptSym ":" then
        let stop ← sliceBound n [":", "]"]
        let step ← if ← acceptSym ":" then sliceBound n ["]"] else pure none
        expectSym "]"
        trailers n (.expr (sliceCall p start stop step))
      else
        let some i := start
          | expectSym "]"; return ← trailers n (.expr (.method p "__getitem__" []))
        if let .place (.var g) := t.toExpr then
          if ← acceptSym "," then
            let rest ← exprList n "]"
            expectSym "("
            let args ← argList n
            return ← trailers n (.expr (.call (instanceName g ((i :: rest).map typeArgText)) args))
        expectSym "]"
        trailers n (.place (.index p i))
    else if ← atSym "^" then
      -- A binary XOR, whose level reads it.
      if (← peek2).any startsOperand then return t
      let _ ← next
      let p ← t.asPlace "a transfer of a value that is not a place"
      if (← peek) matches some (.sym ".") then trailers n (.place (.transferred p))
      else pure (.expr (.transfer p))
    else if ← acceptSym "(" then
      let args ← argList n
      match t.toExpr with
      | .place (.var f) => trailers n (.expr (.call f args))
      | c => trailers n (.expr (.callValue .unknown c args))
    else pure t

/-- Reads an index or a part of a slice, which is omitted when the next
token is one of the symbols `ends`. -/
def sliceBound (fuel : Nat) (ends : List String) : P (Option Expr) :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    match ← peek with
    | some (.sym s) => if ends.contains s then pure none else some <$> expr n
    | _ => some <$> expr n

/-- Reads a primary expression: a literal, a name, a parenthesized
expression, a tuple, `Tuple[A, B](x, y)`, a list literal, `List[T]()`, `List[T](e₁, …, eₙ)`, or the name `List` before a field
(`atListField`). -/
def primary (fuel : Nat) : P Term :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    match ← peek with
    | some (.int k) => let _ ← next; pure (.expr (.int k))
    | some (.float d) => let _ ← next; .expr <$> floatLiteral d
    | some (.str s) =>
      let _ ← next
      let (text, rest) := stringRest s (← get).toks
      modify fun st => { st with toks := rest }
      pure (.expr (.str text))
    | some (.ident "True") => let _ ← next; pure (.expr (.bool true))
    | some (.ident "False") => let _ ← next; pure (.expr (.bool false))
    | some (.ident "fn") => fnRemoved
    | some (.ident x) =>
      if x == "List" || x == "Array" then
        if let some t ← collectionApplication (annotation n) x then
          return .place (.index (.var x) (.list t []))
      if x == "List" && !(← get).locals.contains x then
        let _ ← next
        if ← atListField then return .place (.var "List")
        expectSym "["
        let t := typeArgument (← annotation n)
        expectSym "]"
        expectSym "("
        match ← exprList n ")" with
        | [] => return .expr (.list (.list t) [])
        | args =>
          return .expr (.listInit t args)
      if appliedGenerics.contains x && (← peek2) == some (.sym "[") && !(← get).locals.contains x then
        let t ← annotation n
        expectSym "("
        return .expr (.list t (← exprList n ")"))
      if isSimdName x && (← peek2) == some (.sym "[") && !(← get).locals.contains x then
        let _ ← next
        return .place (.var (← simdArguments x).simdName)
      pure (.place (.var (← name)))
    | some (.sym "(") =>
      let _ ← next
      if ← acceptSym ")" then return .expr (.call tupleCall [])
      let e ← expr n
      if ← acceptSym "," then return .expr (.call tupleCall (e :: (← exprList n ")")))
      expectSym ")"
      pure (.expr e)
    | some (.sym "[") =>
      let _ ← next
      pure (.expr (.list .unknown (← exprList n "]")))
    | _ => pure (.place (.var (← name)))

/-- Reads the arguments of a call up to its `)`, each a positional one or
`x=e`, where no name of `seen`, those given before, comes again and no
positional one follows (#1740). -/
def argList (fuel : Nat) (seen : List Name := []) : P (List Expr) :=
  match fuel with
  | 0 => fail "a list too long"
  | n + 1 => do
    if ← acceptSym ")" then return []
    let x? ← argName seen
    let e ← expr n
    let e := x?.elim e (keywordArg · e)
    if ← acceptSym "," then pure (e :: (← argList n (x?.toList ++ seen)))
    else
      expectSym ")"
      pure [e]

/-- Reads expressions separated by commas, up to the closing symbol
`close`. -/
def exprList (fuel : Nat) (close : String) : P (List Expr) :=
  match fuel with
  | 0 => fail "a list too long"
  | n + 1 => do
    if ← acceptSym close then pure []
    else
      let e ← expr n
      if ← acceptSym "," then pure (e :: (← exprList n close))
      else
        expectSym close
        pure [e]

/-- A written type, with the arithmetic grammar for value indices. -/
def annotation (fuel : Nat) : P Ty :=
  match fuel with
  | 0 => fail "a type too deeply nested"
  | n + 1 => ty (collectionArgument (arith n [addOps, mulOps])) (n + 1)
end

/-- Keep the enclosing type of a `Self` operand separate from the
source spelling. Replacing it by a bare name would let a local hide
that type. The separator cannot occur in a source name or index, and
prevents tagging the same expression twice. -/
def indexWithSelf (owner s : Name) : Name :=
  if s.contains 'S' && indexSpelling s &&
      (lex s).toOption.any (fun ts => ts.any (·.tok == .ident "Self")) then
    s ++ "$" ++ owner
  else s

/-- Read the saved subscript and recover the type denoted by `Self`
if present. A bare `List` or `Array` in a scalar expression can only
denote a local. -/
def writtenIndex : Ty → Option (Expr × Option Name)
  | .struct s => do
    guard (!s.startsWith "$")
    let (s, owner) ← if s.contains '$' then
        match s.splitOn "$" with
        | [body, owner] => if Core.Name.isStructName owner then some (body, some owner) else none
        | _ => none
      else some (s, none)
    guard (indexSpelling s)
    let toks ← (lex s).toOption
    let (e, rest) ← ((arith (10 * toks.length + 100) [addOps, mulOps]).run
      { toks, lines := [], bodies := [], locals := ["List", "Array"] }).toOption
    guard (rest.toks.all (·.tok == .newline) && scalarIndex e)
    pure (e, owner)
  | _ => none

end MojoGrimoire.Parse
