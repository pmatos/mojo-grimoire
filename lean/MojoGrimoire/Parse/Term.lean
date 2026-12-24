import MojoGrimoire.Check.PointerMethods
import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Parse.CollectionArguments
import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.Parser
import MojoGrimoire.Parse.RefCalls

/-!
What a postfix chain reads: a place or an expression, the place that a
further postfix form reads from it, and what brackets and dots after a name
or a member mean. `MojoGrimoire.Parse.chain` reads the chain itself.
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
  | .expr e@(.list (.listIter _ (.pointer ..)) _) => callPlace e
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

/-- Keep the enclosing type of a `Self` operand separate from the
source spelling. Replacing it by a bare name would let a local hide
that type. The separator cannot occur in a source name or index, and
prevents tagging the same expression twice. -/
def indexWithSelf (owner s : Name) : Name :=
  if s.contains 'S' && indexSpelling s &&
      (lex s).toOption.any (fun ts => ts.any (·.tok == .ident "Self")) then
    s ++ "$" ++ owner
  else s

/-- Reads `()`. -/
def noArguments : P Unit := do
  expectSym "("
  expectSym ")"

/-- Reads what follows the pointer type `t` in an expression: `.unsafe_dangling()`,
or the arguments that make a pointer, which `args` reads. -/
def pointerFrom (t : Ty) (args : P (List Expr)) : P Expr := do
  if (← atSym ".") && (← peek2) == some (.ident Check.danglingName) then
    let _ ← next
    let _ ← next
    noArguments
    return Check.danglingPointer t
  expectSym "("
  return .list t (← args)

/-- The arguments of a call for new memory (`MojoGrimoire.Check.newMethod`): how
many values, and the alignment, which has a name. Others leave the call with
more arguments than it takes. -/
def memoryArguments (args : List Expr) : List Expr :=
  match args.map splitKeyword with
  | [(none, n)] | [(some "count", n)] => [n]
  | [(none, n), (some "alignment", a)] | [(some "count", n), (some "alignment", a)] |
    [(some "alignment", a), (some "count", n)] => [n, a]
  | es => if es.isEmpty || es.length > 2 then es.map (·.2) else es.map (·.2) ++ [.int 1, .int 1]

/-- Reads the type of the values of `unsafe_stack_allocation[n, T]`: `type`, or
the `DType` of numbers. -/
def stackedType (type : P Ty) : P Ty := do
  if (← peek) == some (.ident "DType") && (← peek2) == some (.sym ".") then
    let _ ← next
    let _ ← next
    let some t := NumTy.ofDType? (← memberName) | fail "outside the subset: memory for values of this type"
    return .num t
  type

/-- Reads the call of a function with arguments in brackets, whose method is `m`
(`MojoGrimoire.Check.typedMethods`): `size_of[T]()`, `unsafe_alloc[T](n)`,
`unsafe_stack_allocation[n, T]()` or `unsafe_memset_zero[count=n](p)`. Here `type` reads `T`, `value` an expression
and `args` the arguments. -/
def typedQuestion (m : Name) (type : P Ty) (value : P Expr) (args : P (List Expr)) : P Expr := do
  let f ← name
  expectSym "["
  if m == Check.bracketMark then
    let x ← name
    expectSym "="
    let v ← value
    expectSym "]"
    expectSym "("
    return .call f ((← args) ++ [keywordArg (if fillingFunctions.contains f then inBrackets x else x) v])
  let ask (t : Ty) (es : List Expr) : P Expr := do
    return .method (← callPlace (Check.danglingPointer (.listIter t (.pointer .changing .untracked)))) m es
  if m == Check.stackMethod then
    let n ← value
    expectSym ","
    let t ← stackedType type
    let alignment ← if ← acceptSym "," then
        expectKw "alignment"
        expectSym "="
        pure [← value]
      else pure []
    expectSym "]"
    noArguments
    ask t (n :: alignment)
  else
    let t ← type
    expectSym "]"
    if m == Check.newMethod then
      expectSym "("
      ask t (memoryArguments (← args))
    else
      noArguments
      ask t []

/-- Reads `Span[T, o](unsafe_ptr=p, length=n)`, where `type` reads the type and
`args` the arguments, when that is what comes next. -/
def viewFrom? (type : P Ty) (args : P (List Expr)) : P (Option Expr) := do
  let .ok (.listIter _ (.view access), rest) := type.run (← get) | return none
  unless [.sym "(", .ident "unsafe_ptr"].isPrefixOf (rest.toks.map (·.tok) |>.take 2) do return none
  set rest
  let _ ← next
  let view := Expr.call "Span" (← args)
  if access == .reading then return some (.method (← callPlace view) "$reading" []) else return some view

/-- Reads what follows the applied type `t` in an expression: the arguments
that make a value of it, which `values` reads, or, after an `Atomic[T]`, the
call of an operation, `.m(…)`, whose arguments `args` reads (#1906). A `Layout`
takes named arguments, and `.single()` makes one of a single place (#1822). The
arguments of an owner may have names too. -/
def appliedCall (t : Ty) (values args : P (List Expr)) : P Expr := do
  let generic := match t with
    | .fn _ r _ => appliedGeneric? r
    | _ => none
  if generic == some layoutOwner then
    if ← acceptSym "." then
      expectKw "single"
      noArguments
      return .list t [keywordArg "length" (.int 1)]
    expectSym "("
    return .list t (← args)
  if generic == some "Atomic" && (← acceptSym ".") then
    let m ← memberName
    expectSym "("
    return .list t [.call (staticMark ++ pointedForm m) (← args)]
  expectSym "("
  return .list t (← if [allocationOwner, thinOwner, singleOwner].any (generic == some ·) then args else values)

end MojoGrimoire.Parse
