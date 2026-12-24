import MojoGrimoire.Check.Reach
import MojoGrimoire.Parse.Assigned
import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.ConversionOrder
import MojoGrimoire.Parse.InferLine

/-!
Statements that run before the statement being read (#1753).

An expression whose value takes statements of its own to make, as that of a
conditional does (`MojoGrimoire.Parse.BodyScope.lower`), has them added here,
one by one, with the types in scope after each. Hidden variables hold what they
compute. What the expression evaluates earlier is evaluated in the same way
first (`BodyScope.hoist`), so that the order of the text stays.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The types in scope, and the inferred statements made so far, the last
first. -/
structure Lowering where
  env : TyEnv
  done : List Stmt := []

/-- A step that may add statements before the one that is read. -/
abbrev LowerM := StateM Lowering

/-- Adds the statement `s`, once inferred, before the statements `rest` of its
block. -/
def BodyScope.emitBefore (sc : BodyScope) (s : Stmt) (rest : List Stmt) : LowerM Unit :=
  modify fun st =>
    let (ss, env) := sc.inferLine st.env s rest
    { env, done := ss.reverse ++ st.done }

/-- Adds the statement `s`, once inferred. -/
def BodyScope.emit (sc : BodyScope) (s : Stmt) : LowerM Unit := sc.emitBefore s []

/-- The statements that `m` adds, as a block of their own. -/
def asBlock (m : LowerM Unit) : LowerM (List Stmt) := do
  let outer ← get
  set { outer with done := [] }
  m
  let block := (← get).done.reverse
  set outer
  pure block

/-- A name for a hidden variable, which no other in scope has. -/
def hiddenName : LowerM Name := do pure (condMark ++ toString (← get).env.vars.length)

/-- The value of the hidden variable `h`, moved out of it, or read when its
type is passed by value. -/
def BodyScope.heldValue (sc : BodyScope) (h : Name) : LowerM Expr := do
  let byValue := ((← get).env.lookup h).any (byValueIn sc.prog)
  pure (if byValue then .place (.transferred (.var h)) else .transfer (.var h))

/-- The type of the expression `e` where `exp` is expected, before it
converts to that type. -/
def BodyScope.typeOf (sc : BodyScope) (env : TyEnv) (exp : Ty) (e : Expr) : Option Ty :=
  let r := inferOwn sc.prog env exp (onceAssigned e)
  (materialized r.1 r.2).filter (· != .unknown)

/-- Whether the inferred arm `e` is a value that a call or an operation
makes, and not a place, a transfer, a constant or a reference. -/
def madeByCall (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match e with
  | .place _ | .transfer _ => false
  | e => !constantArg e && !env.refResult prog e

/-- Gives the value of the arm `e` of a conditional of the type `t` to
`put`: at once when it is a place, and otherwise once it is made, or
converted by an initializer, in a variable of its own, also when it names the variable `target`, which `put`
changes. -/
def BodyScope.giveArm (sc : BodyScope) (put : Expr → LowerM Unit) (target : Option Name) (t : Ty)
    (e : Expr) : LowerM Unit := do
  let env := (← get).env
  let (e', u) := inferExpr sc.prog env .unknown e
  let own := target.any fun x => Expr.names x e
  -- A pointer in an arm may point to less than the conditional.
  if isPointer t && u != some t then return ← put (.list t [e])
  let converts := (u.bind (implicitInit? sc.prog · t)).isSome
  if t == .noneType || !own && !madeByCall sc.prog env e' && (u == some t || constantArg e' && !converts) then put e
  else
    let h ← hiddenName
    sc.emit (.decl h t (some e))
    put (.transfer (.var h))

/-- What the hidden variable of a comprehension of the type `t` starts as: the
value that the type makes without an argument. A type that has none has no
`append` either. -/
def emptyValue : Ty → Option Expr
  | .list u => some (.list (.list u) [])
  | .struct s => some (.call s [])
  | _ => none

/-- Whether a value of the type `t` has a method `append` that takes one
value. -/
def appends (prog : Program) (t : Ty) : Bool :=
  t matches .list _ || (methodSig prog t "append" 1) matches .ok _

/-- What `m` gives, with nothing that it adds kept. -/
def dryRun {α : Type} (m : LowerM α) : LowerM α := do
  let before ← get
  let r ← m
  set before
  pure r

/-- The type of the elements of the literals of the type `t`. -/
def elementsOf (prog : Program) (t : Ty) (n : Nat) : List Ty :=
  match t with
  | .list u | .array u _ => List.replicate n u
  | t => (tupleTypes? prog t).getD []

/-- The use of the second operand `e` of a chain that the comparisons after
the first take, once the first has run, given its two uses as a borrowed one
(`twoUses`): the value of a place is moved or copied into a hidden variable,
by a getter too, and any other stays as it is. -/
def BodyScope.keepSecond (sc : BodyScope) (e : Expr) : LowerM Expr := do
  match e with
  | .place (.transferred _) => pure e
  | .place _ =>
    let h ← hiddenName
    sc.emit (.decl h .unknown (some e))
    sc.heldValue h
  | e => pure e

/-- The value of a chain whose first comparison is `e` and whose last operand so
far is `middle`, before the comparisons `links`, when each comparison is one of
literals. -/
def BodyScope.literalChain? (sc : BodyScope) (env : TyEnv) (e middle : Expr) (links : List Expr) : Option Bool :=
  let first := match flowLiteral (inferExpr sc.prog env .unknown e).1 with
    | some (.boolean x) => some x
    | _ => none
  match links with
  | [] => first
  | .binary op _ b :: links => first.bind fun x => (sc.literalChain? env (.binary op middle b) b links).map (x && ·)
  | _ => none

/-- The parts of the conditional `e`, if it is one that makes a value. -/
def valueConditional? (prog : Program) (env : TyEnv) : Expr → Option (Expr × Expr × Expr)
  | .call "$if" [c, a, b] =>
    if (env.picked prog a b).isNone && (env.pickedAfter prog a b).isNone then some (c, a, b) else none
  | _ => none

/-- The type of the value that the conditional `e` makes where the type `exp` is
expected, when it can be made in place: any other than `None`, and no other than
`exp` where one is. -/
def BodyScope.typeInPlace? (sc : BodyScope) (env : TyEnv) (exp : Ty) (e : Expr) : Option Ty := do
  let t ← sc.typeOf env exp e
  guard (t != .noneType && (exp == .unknown || t == exp))
  pure t

/-- Whether an assignment to the place `p` stores into it directly: it is a
variable, what a returned reference points to, or a field or an element of
one that no setter writes, whose index runs no call. -/
def storesDirectly (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ => true
  | .field p _ => storesDirectly prog env p
  | .index p i => storesDirectly prog env p && !lateBase prog env p &&
      (declaredMethod prog (env.placeTy prog p) "__getitem__").isNone &&
      !exprRunsCall (inferExpr prog env .unknown i).1
  | .deref _ e => env.refResult prog (inferExpr prog env .unknown e).1
  | _ => false

/-- Assigns `e` to the place `p` of the type `t`, and gives the value of the
assignment (#1819): the place, or for a type passed by value what was assigned. -/
def BodyScope.assignTo (sc : BodyScope) (p : Place) (t : Ty) (e : Expr) : LowerM Expr := do
  if !registerValue sc.prog t then
    sc.emit (.assign p e)
    return .place p
  let h ← hiddenName
  sc.emit (.decl h t (some e))
  sc.emit (.assign p (.place (.var h)))
  sc.heldValue h

/-- Whether `p.m(es)` calls a static method (`staticCall`) and finding `p` runs
something. -/
def TyEnv.findsForStatic (env : TyEnv) (prog : Program) (p : Place) (m : Name) (es : List Expr) : Bool :=
  !foundFreely p && prog.structs.any (·.statics.contains m) &&
    (bindMethod prog env p m es) matches .call "$static" _

/-- Runs what finding the place `p` runs, and uses nothing else of it (#1819):
its subscripts, and the calls that give values, which end at once. -/
def BodyScope.find (sc : BodyScope) : Place → LowerM Unit
  | .var _ => pure ()
  | .field p _ => sc.find p
  | .transferred (.index p i) => sc.emit (.expr (.transfer (.index p i)))
  | .transferred p => sc.find p
  | .deref _ e => sc.emit (exprStmt e)
  | p => sc.emit (.expr (.place p))

end MojoGrimoire.Parse
