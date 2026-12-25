import MojoGrimoire.Check.PointerMethods
import MojoGrimoire.Parse.CollectionArguments
import MojoGrimoire.Parse.Nested
import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.Orderings
import MojoGrimoire.Parse.Slices
import MojoGrimoire.Parse.Term
import MojoGrimoire.Core.Conditional
import MojoGrimoire.Core.TextTemplate
import MojoGrimoire.Parse.ArgNames
import MojoGrimoire.Parse.LayoutArguments
import MojoGrimoire.Check.ConstantOperand
import MojoGrimoire.Parse.Comprehension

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
to read: `x^.f` borrows the field `f` of `x`, and `x^.m(…)` takes `x` only
for a method whose `self` is `var`. The type of a literal `[…]` is left for
inference, and `List[T]()` is an empty list of `T`, where `T` is a type
argument (`typeArgument`), so `List[None]` is not a list of `None`. `List[T](e₁, …, eₙ)`
is read as a call of `List`'s initializer, which the checker
takes only with one argument, a list or an array of `T` that it copies
(#103), or an integer range when `T` is `Int` (#121, #239).

`List.a` without `[…]` is read as a field of the name `List` when the model
gives the compiler's error for it (`atListField`, #1039): for a name `a` that
`List` lacks, and for a member of `List` that is assigned to. Any other use
of the prelude type without `[…]` is a syntax error. A local variable named
`List` follows the ordinary rules for variables (#232).

`^` after a term is binary XOR when the next token of the logical line can
start an expression and is not `.`, else a transfer.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

mutual
/-- Reads an expression. -/
def expr (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do assignRest n (← valueExpr n)

/-- Reads the rest of a chain of `:=`, which binds more loosely than any
operator, and from the left (#1819). -/
def assignRest (fuel : Nat) (a : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    if ← acceptSym ":=" then assignRest n (.call assignCall [a, ← valueExpr n])
    else if (← acceptKw "var") || (← acceptKw "ref") then pure (.call noOperator [a, ← valueExpr n])
    else pure a

/-- Reads an expression without a `:=` of its own. -/
def valueExpr (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    if ← acceptKw "lambda" then return ← lambdaRest (fun k => expr (min k n)) (fun k => annotation (min k n)) n
    condRest n (← orRest n (← andExpr n))

/-- Reads the rest of the conditional `a if c else b` (#1753). -/
def condRest (fuel : Nat) (a : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    unless ← acceptKw "if" do return a
    let c ← orRest n (← andExpr n)
    unless ← acceptKw "else" do
      failMissing "expected 'else' clause in ternary; add 'else' and the false branch"
    pure (.call condCall [c, a, ← valueExpr n])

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
      compareRest n (← arith n binaryLevels)

/-- Reads an operand of a comparison after its operator. A `not` there takes
the rest of the comparisons with it: `a == not b < c` is `a == (not b < c)`. -/
def comparand (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do if ← atKw "not" then notExpr n else arith n binaryLevels

/-- Reads the comparison whose first operand is `a`, or the chain of them
(#1819), if a comparison operator is next. -/
def compareRest (fuel : Nat) (a : Expr) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    match ← comparisonOp with
    | none => pure a
    | some compare =>
      let first := compare a (← comparand n)
      match ← chainLinks n with
      | [] => pure first
      | links => pure (.call chainCall (first :: links))

/-- Reads the comparisons of a chain after the first, each with
`chainMiddle` as its left operand. There `is not x` is `is (not x)`, and
`not in` is no operator. -/
def chainLinks (fuel : Nat) : P (List Expr) :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    let middle : Expr := .place (.var chainMiddle)
    if ← acceptKw "is" then
      let b ← comparand n
      return .call isCall [middle, b] :: (← chainLinks n)
    if ← atKw "not" then fail "unexpected token in expression"
    match ← comparisonOp with
    | none => pure []
    | some compare =>
      let b ← comparand n
      pure (compare middle b :: (← chainLinks n))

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
    if ← acceptKw "not" then .unary .not <$> notExpr n
    else if ← acceptSym "-" then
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

/-- Reads the postfix forms after the term `t` in source order. A name
with arguments in brackets that are no index, `f[A, B]`, is the name of an
instance of `f` (`MojoGrimoire.Parse.appliedPlace`, #1333); with one, it
stays an index until the generic functions are
known (`MojoGrimoire.Parse.explicitCall`). -/
def trailers (fuel : Nat) (t : Term) : P Term :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    if ← atSym "." then
      -- A missing member name is reported at the dot, even across a line break.
      let some (.ident _) ← peek2 | fail "expected a name"
      let _ ← next
      let f ← memberName
      if ← castNext f then
        let u ← simdArguments "Scalar"
        noArguments
        return ← trailers n (.expr (.call u.name [t.toExpr]))
      let p ← t.asPlace
      if Check.castMethods.contains f && (← atSym "[") then
        let _ ← next
        let u ← pointerCast f (annotation n) n
        noArguments
        return ← trailers n (.expr (.list u [.method p f []]))
      if ← orderingNext f then
        let k ← orderingArgument f
        expectSym "("
        return ← trailers n (.expr (.method p (orderedForm f) (.int k :: (← argList n))))
      if ← acceptSym "(" then
        let args ← argList n
        if f == "copy" && args.isEmpty then trailers n (.expr (.copy p))
        else trailers n (.expr (.method p f args))
      else
        trailers n (.place (.field p f))
    else if ← atSym "[" then
      let p ← t.asPlace
      if let some q ← appliedCallee p (appliedPlace (expr n) (expr n) (annotation n) n p) then
        return ← trailers n (.place q)
      let _ ← next
      if ← atIndexName then return ← trailers n (.place (.index p (indices (← argList n [] "]"))))
      let start ← sliceBound n [":", "]"]
      if ← acceptSym ":" then
        let (stop, step) ← sliceRest (sliceBound n)
        let rest ← if ← acceptSym "," then argList n [] "]" else expectSym "]" *> pure []
        if rest.isEmpty then trailers n (.expr (sliceCall p start stop step))
        else trailers n (.place (.index p (indices (sliceIndex start stop step :: rest))))
      else
        let some i := start
          | expectSym "]"; return ← trailers n (.expr (.method p "__getitem__" []))
        if ← acceptSym "," then
          return ← trailers n (.place (.index p (indexOf i (← argList n [] "]"))))
        expectSym "]"
        trailers n (.place (.index p i))
    else if ← atSym "^" then
      -- A binary XOR, whose level reads it.
      if (← peek2).any startsOperand then return t
      let _ ← next
      if Check.constantOperand t.toExpr then return ← trailers n (.expr (.transfer (← callPlace t.toExpr)))
      match t with
      | .expr (.transfer _) | .expr (.binary ..) | .expr (.unary ..) => return ← trailers n t
      | _ => pure ()
      let p ← t.asPlace
      if (← peek) matches some (.sym ".") then trailers n (.place (.transferred p))
      else if ← atSym "^" then trailers n (.expr (.transfer p))
      else pure (.expr (.transfer p))
    else if ← acceptSym "(" then
      let args ← argList n
      match t.toExpr with
      | .place (.var f) => trailers n (.expr (.call f args))
      | c@(.place (.field p m)) =>
        trailers n (.expr (if takesBrackets m then .method p m args else .callValue .unknown c args))
      | c => trailers n (.expr (.callValue .unknown c args))
    else pure t

/-- Reads an index or a part of a slice, which is omitted when the next
token is one of the symbols `ends`. -/
def sliceBound (fuel : Nat) (ends : List String) : P (Option Expr) :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    match ← peek with
    | some (.sym s) => if ends.contains s then pure none else some <$> valueExpr n
    | _ => some <$> valueExpr n

/-- Reads a primary expression: a literal, a name, a parenthesized
expression, a tuple, `Tuple[A, B](x, y)`, a list literal, `List[T]()`, `List[T](e₁, …, eₙ)`, or the name `List` before a field
(`atListField`) or a call, `List(x)`. -/
def primary (fuel : Nat) : P Term :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    match ← peek with
    | some (.int k) => let _ ← next; pure (.expr (.int k))
    | some (.float d) => let _ ← next; .expr <$> floatLiteral d
    | some (.str s) =>
      let _ ← next
      let (text, line, rest) := stringRest s (← get).last (← get).toks
      modify fun st => { st with toks := rest, last := line }
      pure (.expr (.str text))
    | some (.ident "True") => let _ ← next; pure (.expr (.bool true))
    | some (.ident "False") => let _ ← next; pure (.expr (.bool false))
    | some (.ident "fn") => fnRemoved
    | some (.ident "var") => declaredHere "var" (primary n)
    | some (.ident "ref") => declaredHere "ref" (primary n)
    | some (.ident "comptime") =>
      let _ ← next
      unless ← acceptSym "(" do fail "expected '(' after 'comptime'"
      let e ← expr n
      expectSym ")"
      pure (.expr (.call ctValueCall [e]))
    | some (.ident x) =>
      if ← atTypeOf then return .place (.var (← typeOfText (expr n) (annotation n) n))
      let applied := bareTy (expr n) (collectionArgument (arith n [addOps, mulOps])) (n + 1)
      if x == "List" || x == "Array" then
        if let some t ← collectionApplication applied x then
          return .place (.index (.var x) (.list t []))
      if x == "List" && !(← get).locals.contains x then
        let _ ← next
        unless ← acceptSym "[" do
          if (← atSym ".") && !(← atListField) then fail "a method of `List` as a value"
          return .place (.var "List")
        let t := typeArgument (← heldType (annotation n))
        let _ ← acceptSym ","
        expectSym "]"
        unless (← acceptSym "(") do return .expr (typeValue (.list t))
        match ← argList n with
        | [] => return .expr (.list (.list t) [])
        | args =>
          return .expr (.listInit t args)
      if let some e ← openCollection? x (argList n) (exprList n ")") then return .expr e
      if (← appliesHere x) && (← bracketsFollow x) then
        let t ← applied
        return ← appliedTerm x t (exprList n ")") (argList n)
      if (Check.pointerNames.lookup x).isSome && (← bracketsFollow x) then
        return .expr (← pointerFrom (pointerApplied (← applied)) (argList n))
      if ← fenceNext x then return .expr (← fenceCall)
      if ← foreignHere x then return .expr (← foreignMade x applied (argList n))
      if let some m := Check.typedMethods.lookup x then
        if (← get).imports.contains x && (← bracketsFollow x) then
          return .expr (← typedQuestion m (annotation n) (expr n) (argList n))
      if x == "Span" && (← bracketsFollow x) then
        if let some e ← viewFrom? applied (argList n) then return .expr e
      if let some e ← originCall? x (expr n) applied (argList n) n then return .expr e
      if isSimdName x && (← bracketsFollow x) then
        let _ ← next
        return .place (.var (← simdTypeName x (bracketText (expr n) (annotation n) n)))
      if x == "Array" && !(← get).locals.contains x && (← bracketsFollow x) then
        if let some t ← typeAlone? applied then return .expr (typeValue t)
      pure (.place (.var (← name)))
    | some (.sym "(") =>
      let _ ← next
      if ← acceptSym ")" then return .expr (.call tupleCall [])
      let e ← expr n
      if ← acceptSym "," then return .expr (.call tupleCall (e :: (← exprList n ")")))
      expectSym ")"
      pure (.expr e)
    | some (.sym ".") => .expr <$> memberOfExpected (argList n)
    | some (.sym "[") =>
      if let some e ← comprehension? (expr n) (arith n binaryLevels) (do orRest n (← andExpr n)) n then
        return .expr e
      let _ ← next
      pure (.expr (.list .unknown (← exprList n "]")))
    | some (.sym "{") =>
      if let some e ← comprehension? (expr n) (arith n binaryLevels) (do orRest n (← andExpr n)) n then
        return .expr e
      let _ ← next
      .expr <$> braces n [] []
    | some (.sym "t\"") => .expr <$> .call templateCall <$> templateParts n ""
    | some (.indent _) => fail "a line at the column of no statement"
    | _ => fail "expected an expression"

/-- Reads a t-string and those right after it, which are parts of one
(#1820), after the text `before`. -/
def templateParts (fuel : Nat) (before : String) : P (List Expr) :=
  match fuel with
  | 0 => fail "too long"
  | n + 1 => do
    let _ ← acceptSym templateOpen
    let some (.str s) ← peek | fail "a t-string without an end"
    let _ ← next
    let text := before ++ s
    if ← acceptSym templateClose then
      if ← atSym templateOpen then templateParts n text else pure [.str text]
    else
      expectSym "{"
      let e ← expr n
      expectSym "}"
      pure (.str text :: e :: (← templateParts n ""))

/-- Reads the arguments of a call up to its `)`, each a positional one or
`x=e` (`argName`), after those of the names `seen`, or the indices of a
subscript up to its `]` (#1740, `argument`). -/
def argList (fuel : Nat) (seen : List Name := []) (close := ")") : P (List Expr) :=
  match fuel with
  | 0 => fail "a list too long"
  | n + 1 => do
    if ← acceptSym close then return []
    let x? ← argName seen (close != ")")
    let named := x?.toList.filter (· != valuesMark)
    let e := argument x? (← if close == "]" then keywordIndex n !(named.erase keywordsMark).isEmpty else expr n)
    if ← acceptSym "," then pure (e :: (← argList n (if close == "}" then [] else named ++ seen) close))
    else
      expectSym close
      pure [e]

/-- Reads what follows the keys `ks` and the values `vs` in braces, up to
the `}`. -/
def braces (fuel : Nat) (ks vs : List Expr) : P Expr :=
  match fuel with
  | 0 => fail "braces too long"
  | n + 1 => do
    if ← acceptSym "}" then return bracesCall ks vs
    if vs.isEmpty && (← peek2) == some (.sym "=") then
      let args := ks ++ (← argList n [] "}")
      return .call (if (layoutLength? args).isSome then layoutCall else namedBraces) args
    let ks := ks ++ [← expr n]
    let vs ← if ks.length == vs.length + 1 && (ks.length == 1 || !vs.isEmpty) && (← acceptSym ":")
      then pure (vs ++ [← expr n]) else pure vs
    unless vs.isEmpty || vs.length == ks.length do fail "expected ':' in a dictionary literal"
    if ← acceptSym "," then braces n ks vs else
      expectSym "}"
      return bracesCall ks vs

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
        unless ← acceptSym close do (if close == "]" then fail else failMissing) s!"expected `{close}`"
        pure [e]

/-- Reads one of several indices, given by keyword if it is `named`. -/
def keywordIndex (fuel : Nat) (named : Bool) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    let start ← if ← atSym ":" then pure none else some <$> expr n
    unless ← acceptSym ":" do return start.getD (.int 0)
    let (stop, step) ← sliceRest (sliceBound n)
    return if named then keywordSlice start stop step else sliceIndex start stop step

/-- A written type, with the arithmetic grammar for value indices. -/
def annotation (fuel : Nat) : P Ty :=
  match fuel with
  | 0 => fail "a type too deeply nested"
  | n + 1 => do
    if let some v ← bareTextView [.newline, .sym ";"] then return .struct v
    ty (expr n) (collectionArgument (arith n [addOps, mulOps])) (n + 1)
end

end MojoGrimoire.Parse
