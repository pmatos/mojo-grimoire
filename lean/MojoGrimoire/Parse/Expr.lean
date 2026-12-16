import MojoGrimoire.Parse.Parser
import MojoGrimoire.Parse.Slices
import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Parse.RefCalls

/-!
The parsing of expressions, with Mojo's precedence, loosest first: `or`,
`and`, `not`, comparisons, `+` and `-`, `*`, `//` and `%`, unary `-` and `~`, and
then the postfix forms of a primary expression.

A field, an index or a transfer after a call reads the location that the
call names (`MojoGrimoire.Parse.bindCall`, #83).

A postfix chain starts from a primary expression. From a name, it stays a
place while it reads fields and indices; `x^`, `x.copy()`, a method call
`x.m(…)`, a slice `x[a:b:c]` and a call `f(…)` make it an expression. Parentheses around a name preserve
that call. A call of another term, such as `xs[0](…)` or `g()(…)`, calls
its value (`callValue`, #418). `x^` followed by `.`
stays a place, `transferred x`, whose fields and methods the chain goes on
to read: the compiler reads `x^.f` as the field `f` of `x`, which it
borrows, and `x^.m(…)` as a call on `x` that takes it only for a method
whose `self` is `var`. The type of a literal `[…]` is left for
inference, and `List[T]()` is an empty list of `T`, where `T` is a type
argument (`typeArgument`), so `List[None]` is not a list of `None`. `List[T](e₁, …, eₙ)`
with arguments is read as a call of `List`'s initializer, which the checker
accepts only for one argument, a list or an array of `T` that it copies
(#103), or an integer range when `T` is `Int` (#121, #239), and rejects
otherwise (#46). The compiler also accepts other iterables, which are
outside the subset.

`List.a` without `[…]` is read as a field of the name `List` when the model
gives the compiler's error for it (`atListField`, #1039): for a name `a` that
`List` lacks, and for a member of `List` that is assigned to. Any other use
of the prelude type without `[…]` is a syntax error. A local variable named
`List` follows the ordinary rules for variables (#232).

`^` is also binary XOR, which is outside the subset. As in the compiler,
`^` after a term is XOR when the next token of the logical line can start
an expression and is not `.`, and a transfer otherwise.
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
the location that a call names, bound as `bindCall` says. Any other value
is `message`. -/
def Term.asPlace (clean : Bool) (message : String) : Term → P Place
  | .place p => pure p
  | .expr e@(.call ..) | .expr e@(.method ..) | .expr e@(.copy ..) => bindCall clean e
  | .expr _ => fail message

/-- The comparison operators. -/
def compOps : List (String × BinOp) :=
  [("<", .lt), ("<=", .le), (">", .gt), (">=", .ge), ("==", .eq), ("!=", .ne)]

/-- The additive operators. -/
def addOps : List (String × BinOp) := [("+", .add), ("-", .sub)]

/-- The multiplicative operators. -/
def mulOps : List (String × BinOp) := [("*", .mul), ("//", .floorDiv), ("%", .mod)]

/-- The operator among `ops` that the next token is, read if it is there. -/
def acceptOp (ops : List (String × BinOp)) : P (Option BinOp) := do
  match ← peek with
  | some (.sym s) => match ops.lookup s with
    | some op => let _ ← next; pure (some op)
    | none => pure none
  | _ => pure none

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
  | .int _ | .str _ => true
  | .ident x => !nonOperandKeywords.contains x
  | .sym s => ["+", "-", "~", "*", "(", "[", "=="].contains s
  | .decimalPoint | .lineSemi _ | .newline | .indent _ | .dedent => false

/-- Whether, after the name `List`, a field of it is next that the model
reads: a name that `List` lacks, or a member of `List` that an assignment,
augmented or not, follows. -/
def atListField : P Bool := do
  match ← peek, ← peek2 with
  | some (.sym "."), some (.ident a) =>
    if !Check.listAttributes.contains a then pure true
    else
      let assigned := match ← peek3 with
        | some (.sym s) => ["=", "+=", "-=", "*="].contains s
        | _ => false
      pure (Check.listImmutableMembers.contains a && assigned)
  | _, _ => pure false

/-- After the first string literal of an expression, join the decoded
text of every adjacent literal (#1205). A docstring must still be a
single token, so only a primary expression reads a run. -/
def stringRest (s : String) : List Token → String × List Token
  | ⟨.str t, _⟩ :: rest => stringRest (s ++ t) rest
  | toks => (s, toks)

/-- A local `List` or `Array` can be a plain variable or a subscript
like `List[i]`. Only the type-shaped forms need their own treatment:
`List[T](…)`, `Array[T, n]` and an index that is a type name rather than
a variable. Inference resolves them using the receiver's type (#232). -/
def collectionApplication (fuel : Nat) (x : Name) : P (Option Ty) := do
  let st ← get
  unless st.locals.contains x do return none
  let .ok (t, rest) := (ty fuel).run st | return none
  if let .list _ := t then
    let called := rest.toks.head?.any (·.tok == .sym "(")
    if !called && (st.toks[2]?).any (fun tok => match tok.tok with
        | .ident y => y == "True" || y == "False" || y == "None" || st.locals.contains y
        | _ => false) then return none
  set rest
  return some t

mutual
/-- Reads an expression. -/
def expr (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    let a ← andExpr n
    orRest n a

/-- Reads the rest of a chain of `or`. -/
def orRest (fuel : Nat) (a : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    if ← acceptKw "or" then
      sawEffect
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
      sawEffect
      andRest n (.binary .and a (← notExpr n))
    else pure a

/-- Reads `not e`, or a comparison. -/
def notExpr (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    if ← acceptKw "not" then
      let a ← notExpr n
      sawEffect
      pure (.unary .not a)
    else
      let a ← sum n
      match ← acceptOp compOps with
      | some op =>
        let b ← sum n
        sawEffect
        pure (.binary op a b)
      | none => pure a

/-- Reads a sum. -/
def sum (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do sumRest n (← product n)

/-- Reads the rest of a sum. -/
def sumRest (fuel : Nat) (a : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    match ← acceptOp addOps with
    | some op =>
      let b ← product n
      sawEffect
      sumRest n (.binary op a b)
    | none => pure a

/-- Reads a product. -/
def product (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do productRest n (← unaryExpr n)

/-- Reads the rest of a product. -/
def productRest (fuel : Nat) (a : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    match ← acceptOp mulOps with
    | some op =>
      let b ← unaryExpr n
      sawEffect
      productRest n (.binary op a b)
    | none => pure a

/-- Reads `-e`, `~e` or a postfix chain. A negated integer literal is a negative
literal. -/
def unaryExpr (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    if ← acceptSym "-" then
      match ← unaryExpr n with
      | .int k => pure (.int (-k))
      | e =>
        sawEffect
        pure (.unary .neg e)
    else if ← acceptSym "~" then
      let e ← unaryExpr n
      sawEffect
      pure (.unary .invert e)
    else pure (← chain n).toExpr

/-- Reads a primary expression and its postfix forms. -/
def chain (fuel : Nat) : P Term :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    let clean ← cleanSoFar
    trailers n clean (← primary n)

/-- Reads the postfix forms after the term `t`, where `clean` says whether
nothing with an effect was read before the term. -/
def trailers (fuel : Nat) (clean : Bool) (t : Term) : P Term :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    if ← atSym "." then
      -- A missing member name is reported at the dot, even across a line break.
      let some (.ident _) ← peek2 | fail "expected a name"
      let _ ← next
      let f ← memberName
      let p ← t.asPlace clean "a field or method of a value that is not a place"
      if ← acceptSym "(" then
        let args ← exprList n ")"
        sawEffect
        if f == "copy" && args.isEmpty then trailers n clean (.expr (.copy p))
        else trailers n clean (.expr (.method p f args))
      else
        -- A source field can fail before a later call. Preserve that order.
        if let .var x := p then
          unless (← get).refs.bound.contains x do sawEffect
        trailers n clean (.place (.field p f))
    else if ← acceptSym "[" then
      let p ← t.asPlace clean "an index into a value that is not a place"
      let start ← sliceBound n [":"]
      if ← acceptSym ":" then
        let stop ← sliceBound n [":", "]"]
        let step ← if ← acceptSym ":" then sliceBound n ["]"] else pure none
        expectSym "]"
        sawEffect
        sawSubscript
        trailers n clean (.expr (sliceCall p start stop step))
      else
        let some i := start | fail "an index into a value with no index"
        expectSym "]"
        -- Even on an assignment target, a computed index may be read before the value.
        unless i matches .int _ do sawEffect
        sawSubscript
        trailers n clean (.place (.index p i))
    else if ← acceptSym "^" then
      if (← peek).any startsOperand then fail "a binary `^` (XOR), which is outside the subset"
      let p ← t.asPlace clean "a transfer of a value that is not a place"
      sawEffect
      if (← peek) matches some (.sym ".") then trailers n clean (.place (.transferred p))
      else pure (.expr (.transfer p))
    else if ← acceptSym "(" then
      let args ← exprList n ")"
      sawEffect
      match t.toExpr with
      | .place (.var f) => trailers n clean (.expr (.call f args))
      | c => trailers n clean (.expr (.callValue .unknown c args))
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
expression, a list literal, `List[T]()`, `List[T](e₁, …, eₙ)`, or the name `List` before a field
(`atListField`). -/
def primary (fuel : Nat) : P Term :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    match ← peek with
    | some (.int k) => let _ ← next; pure (.expr (.int k))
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
        if let some t ← collectionApplication n x then
          let args ← if ← acceptSym "(" then exprList n ")" else pure []
          return .expr (.list t args)
      if x == "List" && !(← get).locals.contains x then
        let _ ← next
        if ← atListField then return .place (.var "List")
        expectSym "["
        let t := typeArgument (← ty n)
        expectSym "]"
        expectSym "("
        match ← exprList n ")" with
        | [] => return .expr (.list (.list t) [])
        | args =>
          sawEffect
          return .expr (.listInit t args)
      pure (.place (.var (← name)))
    | some (.sym "(") =>
      let _ ← next
      let e ← expr n
      expectSym ")"
      pure (.expr e)
    | some (.sym "[") =>
      let _ ← next
      pure (.expr (.list .unknown (← exprList n "]")))
    | _ => pure (.place (.var (← name)))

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
end

end MojoGrimoire.Parse
