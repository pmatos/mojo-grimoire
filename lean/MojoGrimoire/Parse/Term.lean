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
  | .expr e@(.unary ..) | .expr e@(.int _) | .expr e@(.num _) | .expr e@(.bool _) => if member then callPlace e else fail message
  | .expr e@(.callValue _ (.place (.index (.var _) _)) _) => callPlace e
  | .expr e@(.binary ..) => if member then callPlace e else fail message
  -- Parentheses around a place keep it a place.
  | .expr (.place p) => pure p
  | .expr e@(.list ..) | .expr e@(.listInit ..) => callPlace e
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

/-- Reads a name declared where a value stands, `var x` or `ref x`, which the
checker rejects, or a tuple after `var`. `target` reads what follows `word`. -/
def declaredHere (word : String) (target : P Term) : P Term := do
  let _ ← next
  match word, ← target with
  | _, e@(.place (.var _)) | "var", e@(.expr (.call "$tuple" _)) => pure (.expr (.call ("$" ++ word) [e.toExpr]))
  | _, _ => fail s!"'{word}' patterns are only valid on the left side of an assignment"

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

/-- Reads `size_of[T]()` or `align_of[T]()`, whose method is `m`, where `type`
reads `T`. -/
def layoutQuestion (m : Name) (type : P Ty) : P Expr := do
  let _ ← next
  let _ ← next
  let t ← type
  expectSym "]"
  noArguments
  return .method (← callPlace (Check.danglingPointer (.listIter t (.pointer .changing .untracked)))) m []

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
takes named arguments, and `.single()` makes one of a single place (#1822). Any
type is made from another value of it by the names `copy` and `move`. -/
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
  if [some (.ident "copy"), some (.ident "move")].contains (← peek) && (← peek2) == some (.sym "=") then
    return .list t (← args)
  return .list t (← values)

/-- Reads `.c` or `.c(…)`, a case or another member of the type that is
expected where it stands (#1810, #1813). `args` reads the arguments. -/
def memberOfExpected (args : P (List Expr)) : P Expr := do
  let some (.ident _) ← peek2 | fail "expected a name"
  let _ ← next
  let c ← memberName
  if ← acceptSym "(" then return .call (caseOfExpected true) (.str c :: (← args))
  return .call (caseOfExpected false) [.str c]

end MojoGrimoire.Parse
