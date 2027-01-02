import MojoGrimoire.Check.Reach
import MojoGrimoire.Parse.Assigned
import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.ConversionOrder
import MojoGrimoire.Parse.InferLine
import MojoGrimoire.Parse.ViewConditional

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

/-- A name for a hidden variable that stands for a `var` parameter. -/
def turnName : LowerM Name := do pure (turnMark ++ toString (← get).env.vars.length)

/-- A name for a hidden variable that holds the element `e` of a literal. -/
def elementName (e : Expr) : LowerM Name := do
  if e matches .place _ then pure (elementMark ++ toString (← get).env.vars.length) else hiddenName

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

/-- The type of the element `e` of a comprehension (`typeOf`).
What it makes holds a view, or a list of them, as one whose type names what it shows (#1820),
and a pointer that a call gives points to what the arguments say. -/
def BodyScope.elementTy (sc : BodyScope) (env : TyEnv) (e : Expr) : Option Ty :=
  let t := sc.typeOf env .unknown e
  if t matches some (.listIter _ (.view _)) | some (.list (.listIter _ (.view _))) | some (.array (.listIter _ (.view _)) _) || t.any holdsPointer then
    (env.heldElement sc.prog (inferOwn sc.prog env .unknown (onceAssigned e))).2 else t

/-- The type that is expected of an arm `.c` of the conditional with the arms `a` and
`b`, where `exp` is expected of it (`armBeside`). -/
def BodyScope.armsTy (sc : BodyScope) (env : TyEnv) (exp : Ty) (a b : Expr) : Ty :=
  let infer := inferExpr sc.prog env .unknown
  if startsExpected a then armBeside exp a b fun _ => infer b else armBeside exp b a fun _ => infer a

/-- Evaluates the arm `e` of a conditional whose arms `a` and `b` have no common type, for
the errors in it (`discardedArm`). The type `t` is expected of `.c`. Braces with names
beside a literal are no value of its type. -/
def BodyScope.dropArm (sc : BodyScope) (t : Ty) (a b e : Expr) : LowerM Unit := do
  let env := (← get).env
  sc.emit (if startsExpected e then .discard (inferExpr sc.prog env t e).1 else
    if namesValues e && namesValues a != namesValues b then
      .discard (.call (noMatchName condCall) (bracedValues (inferExpr sc.prog env .unknown e).1)) else
    discardedArm (inferExpr sc.prog env .unknown) a b e)

/-- Whether the inferred arm `e` is a value that a call or an operation
makes, and not a place, a transfer, a constant or a reference. -/
def madeByCall (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match e with
  | .place _ | .transfer _ => false
  | e => !constantArg e && !env.refResult prog e

/-- The arm `e` of a conditional, without the mark of a place that gives its value, which an
arm of `x or y` has. -/
def Expr.givenPlace : Expr → Expr
  | .withDrops (.place p) [] [] [] => .place p
  | e => e

/-- Whether `e` is a part of a variable that shares nothing with the part `p` of it. -/
def apartFrom (p : Place) (e : Expr) : Bool :=
  match e with
  | .place q => p.isPath && q.isPath && !overlaps p q
  | _ => false

/-- Gives the value of the arm `e` of a conditional of the type `t` to
`put`: at once when it is a place, and otherwise once it is made, or
converted by an initializer, in a variable of its own (`Expr.given`), also when it names the variable of the place `target`,
which `put` changes, but for another field of it (`apartFrom`). -/
def BodyScope.giveArm (sc : BodyScope) (put : Expr → LowerM Unit) (target : Option Place) (t : Ty)
    (e : Expr) : LowerM Unit := do
  let env := (← get).env
  let e := Expr.givenPlace e
  let (e', u) := inferExpr sc.prog env .unknown e
  let own := target.any fun p => Expr.names (splitPlace p).1 e && !apartFrom p e
  -- A pointer in an arm may point to less than the conditional.
  if t matches .listIter _ (.held ..) | .list (.listIter _ (.held ..)) then return ← put e
  if isPointer t && u != some t then return ← put (.list t [e])
  let converts := (u.bind (implicitInit? sc.prog · t)).isSome
  if t == .noneType || !own && !madeByCall sc.prog env e' && (u == some t || constantArg e' && !converts) then put e
  else
    let h ← hiddenName
    sc.emit (.decl h t (some e.given))
    put (.transfer (.var h))

/-- Declares the variable of a conditional whose arms are views of texts, of the type `t` that `known` gives for
what an arm that is a `StaticString` shows, if there is one, and how an arm gives its value to it. The
text of a `StaticString` is held in a variable of its own, for the view to show (#1753). -/
def BodyScope.eitherText (sc : BodyScope) (known : TyEnv → List (Expr × Option Ty) → Option Ty) (t : Ty) (static : Bool) :
    LowerM (Name × Ty × (Expr → LowerM Unit)) := do
  if !static then
    let h ← hiddenName
    sc.emit (.decl h t none)
    return (h, t, fun e => sc.emit (.assign (.var h) e))
  let text ← hiddenName
  sc.emit (.decl text .string (some (.str "")))
  let whole := wholeTextOf (.place (.var text))
  let env := (← get).env
  let t := (known env [inferExpr sc.prog env .unknown whole.1]).getD t
  let h ← hiddenName
  sc.emit (.decl h t none)
  pure (h, t, fun e => do
    if sc.typeOf (← get).env .unknown e == some staticText then
      sc.emit (.assign (.var text) (.call "String" [e]))
      sc.emit (.assign (.var h) whole.1)
    else sc.emit (.assign (.var h) e))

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

/-- The arm of a conditional that is a view, with the places `bases` for those it shows a
part of, and the place of each of its conditionals the variable that says which arm it took. -/
inductive ChosenArm where
  | shown (base : Place) (start stop : Option Expr)
  | either (flag : Name) (test : Expr) (yes no : ChosenArm)

/-- The arm `arm`, with the hidden variables of its conditionals declared. Unless `alike` holds, each
place that is no view yet is first a view of all its elements, one that only `reads` where another
place holds such a view. -/
def BodyScope.chosen (sc : BodyScope) (alike reads : Bool) : ViewArm → LowerM ChosenArm
  | .shown p start stop _ => do
    let t := (← get).env.placeTy sc.prog p
    if alike || (if reads then t matches some (.listIter _ (.view .reading)) else t matches some (.listIter ..)) then
      return .shown p start stop
    let h ← hiddenName
    let whole := sliceCall p none none none
    sc.emit (.decl h .unknown (some (if reads then .method (.deref "$refReading" whole) "as_imm" [] else whole)))
    pure (.shown (.var h) start stop)
  | .either test a b => do
    let flag ← hiddenName
    sc.emit (.decl flag .bool (some (.bool true)))
    pure (.either flag test (← sc.chosen alike reads a) (← sc.chosen alike reads b))

/-- Evaluates the bounds of the arm into the variables `start` and `stop`, where there are any,
and what its conditionals ask before them. -/
def BodyScope.giveBounds (sc : BodyScope) (start stop : Option Name) : ChosenArm → LowerM Unit
  | .shown p a b => do
    if let some h := start then sc.emit (.assign (.var h) (a.getD (.int 0)))
    if let some h := stop then sc.emit (.assign (.var h) (b.getD (.call "len" [.place p])))
  | .either flag test a b => do
    let test := inferCond sc.prog (← get).env test
    let yes ← asBlock do sc.emit (.assign (.var flag) (.bool true)); sc.giveBounds start stop a
    let no ← asBlock do sc.emit (.assign (.var flag) (.bool false)); sc.giveBounds start stop b
    modify fun st => { st with done := .ifElse test yes no :: st.done }

/-- The place that the arm shows a part of, once its conditionals are evaluated: a hidden
view of all that the arm shows, when it is a conditional. -/
def BodyScope.shownPlace (sc : BodyScope) : ChosenArm → LowerM Place
  | .shown p .. => pure p
  | .either flag _ a b => do
    let p := chosenPlace flag (← sc.shownPlace a) (← sc.shownPlace b)
    let h ← hiddenName
    sc.emit (.decl h .unknown (some (sliceCall p none none none)))
    pure (.var h)
where
  /-- The one of two places that the variable `flag` says. -/
  chosenPlace (flag : Name) (p q : Place) : Place :=
    if p == q then p else .deref "$ref" (.call condCall [.place (.var flag), .place p, .place q])

/-- The slice that the conditional with the inferred condition `test` gives,
once the bounds of the arm that it chooses are evaluated in hidden variables.
Of two places of different types, such as a list and a view of another, each
is first a view of all its elements. -/
def BodyScope.chooseView (sc : BodyScope) (test : Expr) (x y : ViewArm) : LowerM Expr := do
  let env := (← get).env
  let nested := x matches .either .. || y matches .either ..
  let types := (x.bases ++ y.bases).map (env.placeTy sc.prog)
  let alike := !nested && types.all (· == types.head?.join)
  let reads := types.any (· matches some (.listIter _ (.view .reading)))
  let a ← sc.chosen alike reads x
  let b ← sc.chosen alike reads y
  let first ← hiddenName
  sc.emit (.decl first .bool none)
  let declared (written : Bool) : LowerM (Option Name) := do
    if !written then return none
    let h ← hiddenName
    sc.emit (.decl h .int none)
    pure (some h)
  let start ← declared (x.starts || y.starts)
  let stop ← declared (x.stops || y.stops)
  let give (arm : ChosenArm) (is : Bool) : LowerM (List Stmt) := asBlock do
    sc.emit (.assign (.var first) (.bool is))
    sc.giveBounds start stop arm
  let yes ← give a true
  let no ← give b false
  modify fun st => { st with done := .ifElse test yes no :: st.done }
  let base := BodyScope.shownPlace.chosenPlace first (← sc.shownPlace a) (← sc.shownPlace b)
  let read (h : Option Name) : Option Expr := h.map fun h => .place (.var h)
  let view := sliceCall base (read start) (read stop) none
  pure (if x.anyReads || y.anyReads then .method (.deref "$refReading" view) "as_imm" [] else view)

/-- The parts of the conditional `e`, if it is one that makes a value, and not
the slice of one of two places. -/
def valueConditional? (prog : Program) (env : TyEnv) : Expr → Option (Expr × Expr × Expr)
  | .call "$if" [c, a, b] =>
    if (env.picked prog a b).isNone && (env.pickedAfter prog a b).isNone && (env.viewArms? prog a b).isNone &&
        (env.eitherView? prog a b).isNone && (env.listArms? prog a b).isEmpty then
      some (c, a, b)
    else none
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
one that no setter writes, whose index runs no call, or any index when what finds the
place has run before (`found`). -/
def storesDirectly (prog : Program) (env : TyEnv) (p : Place) (found := false) : Bool :=
  match p with
  | .var _ => true
  | .field p _ => storesDirectly prog env p found
  | .index p i => storesDirectly prog env p found && !lateBase prog env p (getterOf i) &&
      (declaredMethod prog (env.placeTy prog p) (getterOf i)).isNone &&
      (found || !exprRunsCall (inferExpr prog env .unknown i).1)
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

/-- Whether `p.m(es)` calls a static method (`throughValueCall`) and finding `p` runs
something. -/
def TyEnv.findsForStatic (env : TyEnv) (prog : Program) (p : Place) (m : Name) (es : List Expr) : Bool :=
  !foundFreely p && prog.structs.any (·.statics.contains m) &&
    (bindMethod prog env p m es) matches .call "$static" _

/-- Runs what finding the place `p` runs, and uses nothing else of it (#1819):
its subscripts, its transfers, and the calls that give values, which end at once. A transfer only reads
what it names, but it is one that a reference may be bound to. -/
def BodyScope.find (sc : BodyScope) : Place → LowerM Unit
  | .var _ => pure ()
  | .field p _ => sc.find p
  | .transferred (.index p i) => sc.emit (.expr (.transfer (.index p i)))
  | .transferred p => do
    let env := (← get).env
    if !foundFreely p then
      if storesDirectly sc.prog env p then sc.emit (.expr (.transfer p)) else sc.find p
    else if (env.placeTy sc.prog p).any (registerValue sc.prog) then sc.emit (.discard (.place p))
    else sc.emit (.refDecl (← hiddenName) (.transfer p))
  | .deref _ e => sc.emit (exprStmt e)
  | p => sc.emit (.expr (.place p))

end MojoGrimoire.Parse
