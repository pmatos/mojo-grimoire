import MojoGrimoire.Parse.CollectionArguments
import MojoGrimoire.Parse.Nested
import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.Slices
import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Parse.RefCalls
import MojoGrimoire.Core.Conditional
import MojoGrimoire.Parse.ArgNames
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
operator is such a value only before a `member` or an index (#238, #1813). Any other value
is `message`. A call `f[a](…)` is one of a value only when `f` is no
function with parameters in brackets, and is then outside the subset
(`outsideValueCall`). -/
def Term.asPlace (message : String) (member := false) : Term → P Place
  | .place p => pure p
  | .expr e@(.call ..) | .expr e@(.method ..) | .expr e@(.copy ..) | .expr e@(.str _) => callPlace e
  | .expr e@(.unary ..) => if member then callPlace e else fail message
  | .expr e@(.callValue _ (.place (.index (.var _) _)) _) => callPlace e
  | .expr e@(.listInit ..) | .expr e@(.list (.list _) []) => callPlace e
  | .expr e@(.binary ..) => if member then callPlace e else fail message
  | .expr _ => fail message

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

/-- The declaration that brackets after the place `p` name, as `applied`
reads them (`appliedPlace`). After a member they name a method only when a
call follows: in `m.cells[i, j]` they hold indices (#1740). -/
def appliedCallee (p : Place) (applied : P (Option Place)) : P (Option Place) := do
  let st ← get
  let q ← applied
  if p matches .var _ then return q
  if ← atSym "(" then return q
  set st
  return none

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
    if ← acceptSym ":=" then assignRest n (.call assignCall [a, ← valueExpr n]) else pure a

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
`chainMiddle` as its left operand. There `is not x` is `is (not x)`. -/
def chainLinks (fuel : Nat) : P (List Expr) :=
  match fuel with
  | 0 => fail "an expression too long"
  | n + 1 => do
    let middle : Expr := .place (.var chainMiddle)
    if ← acceptKw "is" then
      let b ← comparand n
      return .call isCall [middle, b] :: (← chainLinks n)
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
      if f == "cast" && (← atSym "[") && [some (.ident "DType"), some (.sym ".")].contains (← peek2) then
        let u ← simdArguments "Scalar"
        expectSym "("
        expectSym ")"
        return ← trailers n (.expr (.call u.name [t.toExpr]))
      let p ← t.asPlace "a field or method of a value that is not a place" (member := true)
      if ← acceptSym "(" then
        let args ← argList n
        if f == "copy" && args.isEmpty then trailers n (.expr (.copy p))
        else trailers n (.expr (.method p f args))
      else
        trailers n (.place (.field p f))
    else if ← atSym "[" then
      let p ← t.asPlace "an index into a value that is not a place" (member := true)
      if let some q ← appliedCallee p (appliedPlace (expr n) (expr n) (annotation n) n p) then
        return ← trailers n (.place q)
      let _ ← next
      if ← atIndexName then return ← trailers n (.place (.index p (indices (← argList n [] "]"))))
      let start ← sliceBound n [":", "]"]
      if ← acceptSym ":" then
        let stop ← sliceBound n [":", "]"]
        let step ← if ← acceptSym ":" then sliceBound n ["]"] else pure none
        expectSym "]"
        trailers n (.expr (sliceCall p start stop step))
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
      let p ← t.asPlace "a transfer of a value that is not a place"
      if (← peek) matches some (.sym ".") then trailers n (.place (.transferred p))
      else pure (.expr (.transfer p))
    else if ← acceptSym "(" then
      let args ← argList n
      match t.toExpr with
      | .place (.var f) => trailers n (.expr (.call f args))
      | c@(.place (.field p m)) =>
        trailers n (.expr (if isVectorMethod m && m.endsWith "]" then .method p m args else .callValue .unknown c args))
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
    | some (.ident "comptime") =>
      let _ ← next
      unless ← acceptSym "(" do fail "expected '(' after 'comptime'"
      let e ← expr n
      expectSym ")"
      pure (.expr (.call ctValueCall [e]))
    | some (.ident x) =>
      if x == "List" || x == "Array" then
        if let some t ← collectionApplication (annotation n) x then
          return .place (.index (.var x) (.list t []))
      if x == "List" && !(← get).locals.contains x then
        let _ ← next
        if (← atListField) || (← atSym "(") then return .place (.var "List")
        expectSym "["
        let t := typeArgument (← heldType (annotation n))
        expectSym "]"
        expectSym "("
        match ← argList n with
        | [] => return .expr (.list (.list t) [])
        | args =>
          return .expr (.listInit t args)
      if (← appliesHere x) && (← peek2) == some (.sym "[") && !(← get).locals.contains x then
        let t ← annotation n
        expectSym "("
        return .expr (.list t (← exprList n ")"))
      if (Check.pointerNames.lookup x).isSome && (← peek2) == some (.sym "[") && !(← get).locals.contains x then
        let t := pointerApplied (← annotation n)
        expectSym "("
        return .expr (.list t (← argList n))
      if isSimdName x && (← peek2) == some (.sym "[") && !(← get).locals.contains x then
        let _ ← next
        return .place (.var (← simdArguments x).name)
      pure (.place (.var (← name)))
    | some (.sym "(") =>
      let _ ← next
      if ← acceptSym ")" then return .expr (.call tupleCall [])
      let e ← expr n
      if ← acceptSym "," then return .expr (.call tupleCall (e :: (← exprList n ")")))
      expectSym ")"
      pure (.expr e)
    | some (.sym "[") =>
      if let some e ← comprehension? (expr n) (do orRest n (← andExpr n)) n then
        return .expr e
      let _ ← next
      pure (.expr (.list .unknown (← exprList n "]")))
    | some (.sym "{") => let _ ← next; .expr <$> braces n [] []
    | some (.indent _) => fail "a line at the column of no statement"
    | _ => fail "expected an expression"

/-- Reads the arguments of a call up to its `)`, each a positional one or
`x=e` (`argName`), after those of the names `seen`, or the indices of a
subscript up to its `]` (#1740). -/
def argList (fuel : Nat) (seen : List Name := []) (close := ")") : P (List Expr) :=
  match fuel with
  | 0 => fail "a list too long"
  | n + 1 => do
    if ← acceptSym close then return []
    let x? ← argName seen (close == "]")
    let e ← if x?.isSome && close == "]" then keywordIndex n else expr n
    let e := x?.elim e (keywordArg · e)
    if ← acceptSym "," then pure (e :: (← argList n (x?.toList ++ seen) close))
    else
      expectSym close
      pure [e]

/-- Reads what follows the keys `ks` and the values `vs` of a dictionary
literal, up to its `}`. -/
def braces (fuel : Nat) (ks vs : List Expr) : P Expr :=
  match fuel with
  | 0 => fail "a dictionary literal too long"
  | n + 1 => do
    if ← acceptSym "}" then return .call dictCall (ks ++ vs)
    let k ← expr n
    unless ← acceptSym ":" do fail "outside the subset: a set literal"
    let (ks, vs) := (ks ++ [k], vs ++ [← expr n])
    if ← acceptSym "," then braces n ks vs else
      expectSym "}"
      return .call dictCall (ks ++ vs)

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

/-- Reads an index given by keyword: an expression, or a slice, as a call
whose name is the slice's (`sliceCall`). -/
def keywordIndex (fuel : Nat) : P Expr :=
  match fuel with
  | 0 => fail "an expression too deeply nested"
  | n + 1 => do
    let start ← sliceBound n [":", "]", ","]
    unless ← acceptSym ":" do
      let some e := start | fail "expected an index"
      return e
    let stop ← sliceBound n [":", "]", ","]
    let step ← if ← acceptSym ":" then sliceBound n ["]", ","] else pure none
    let .method _ m vs := sliceCall (.var "") start stop step | fail "expected a slice"
    return .call m vs

/-- A written type, with the arithmetic grammar for value indices. -/
def annotation (fuel : Nat) : P Ty :=
  match fuel with
  | 0 => fail "a type too deeply nested"
  | n + 1 => do
    if let some v ← bareTextView [.newline, .sym ";"] then return .struct v
    ty (expr n) (collectionArgument (arith n [addOps, mulOps])) (n + 1)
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
