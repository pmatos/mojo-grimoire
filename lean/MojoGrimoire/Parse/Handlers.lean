import MojoGrimoire.Parse.Raised
import MojoGrimoire.Parse.InferUnpack

/-!
The handlers of a `try`, and what a `raise` stands for (#1918).

`raise v` of anything but an `Error` makes the value in a hidden variable and
raises it from there: in the type that the function raises, or in the body of a
`try` in its own type. Each type of error that the body of a `try` can raise
then goes to the first handler, in the order of the text, that has this type or
one that it converts to, and the handler for the rest takes what no handler
before it takes, as errors of one type (`restError`). A `raise` in the body
makes its error in the type of its handler at once where that finds the same
handler. Any other error is converted by the handler, before anything else in
it. A test of the type of the error (`catchCall`) chooses between the handlers
that an error can reach. A handler that none can reach has a variable with no
value.

A bare `raise` raises the variable of the handler, or the current error where
that is an `Error` with no name.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A handler: the type that it names, if any, the name that it gives the
error, if any, and its body as inferred with the given types in scope. -/
structure Handler where
  type : Option Ty
  name : Option Name
  body : TyEnv → List Stmt

/-- The hidden variable that holds an error made before the variables of `env`
grow. -/
def hiddenError (env : TyEnv) : Name := "$error" ++ toString env.vars.length

/-- The statements that `raise` with the operands `args` stands for, before
inference. -/
def raiseStmts (prog : Program) (env : TyEnv) (args : List Expr) : List Stmt := Id.run do
  let plain := [.expr (.call raiseCallee args)]
  let made (t : Ty) (e : Expr) : List Stmt :=
    let x := hiddenError env
    [.decl x t (some e), .expr (.call throwCall [.transfer (.var x)])]
  let raised (e : Expr) (t : Option Ty) : List Stmt :=
    if env.errors.guarded then
      match t with
      | some t => if t == errorTy prog then plain else made .unknown e
      | none => plain
    else match env.errors.goal with
      | some u => if u == errorTy prog then plain else made u e
      | none => plain
  -- `raise .c` in a function that raises `Error` asks for a member of that type.
  let member? : Option Name := match args with
    | [.call f (.str c :: _)] => if f == caseOfExpected true || f == caseOfExpected false then some c else none
    | _ => none
  if let (some c, false, some u) := (member?, env.errors.guarded, env.errors.goal) then
    if u == errorTy prog then return [.discard (.place (.field (.deref "$refError" (.call "Error" [.str ""])) c))]
  let unfit (e : Expr) (t u : Ty) : List Stmt :=
    [.discard e, .expr (.call misraisedCall [typeOperand t, typeOperand u])]
  match args, env.errors.caught with
  | [], some (x, t) =>
    if t == errorTy prog then [.expr (.call raiseCallee [.place (.var x)])]
    else if env.errors.guarded || env.errors.goal.any (· != errorTy prog) then raised (.transfer (.var x)) (some t)
    else [.expr (.call raiseCallee [.transfer (.var x)])]
  | [e], _ =>
    if let (false, some u, true) := (env.errors.guarded, env.errors.goal, takesErrorType e) then return made u e
    let (e', t) := inferExpr prog env .unknown e
    if env.errors.guarded && (e matches .call "$setOf" [] || e' matches .list .unknown [] || isUntypedBraces e') then return made .unknown e
    -- A `try` takes the type of its errors from them, and that of a function has no initializer.
    if env.errors.guarded && e' matches .funRef _ && t matches some (.fn ..) then return [.expr (.call (noMatchName "Error") [])]
    let t := materialized e' t
    if let some t := t then
      if let (false, some u) := (env.errors.guarded, env.errors.goal) then
        -- Nothing is raised where the call that makes the error never returns.
        if t == neverType && u == neverType then return [.expr e]
        if u == neverType || isTraitTy prog u || u == errorTy prog && !errorFits prog t u then return unfit e t u
    if t.isNone && lacksType e && !env.errors.guarded && env.errors.goal.all (· == errorTy prog) then [.expr (.call raiseCallee [raisedOperand e e'])] else raised e t
  | _, _ => plain

/-- What follows the statements `here`, inferred with `env`, where they raise
errors that do not convert to what the function raises. -/
def misraised (prog : Program) (env : TyEnv) (here : List Stmt) : List Stmt :=
  match env.errors.guarded, env.errors.goal with
  | false, some u =>
    ((distinctTypes (blockErrors prog env here)).filter fun t => !errorFits prog t u).map fun t =>
      .expr (.call misraisedCall [typeOperand t, typeOperand u])
  | _, _ => []

/-- Whether moving a value of the type `t` runs code of the program's, an own move
initializer. -/
def movesLoudly (prog : Program) (t : Ty) : Bool :=
  match t with
  | .struct s => ((findStruct prog s).bind (·.moveInit)).isSome
  | _ => false

/-- The end of a `raise` in the body of a `try`: the error at the place `p`, of
the type `t`, made in the hidden variable `x`, raised as one of the type `u`. -/
def raiseAs (prog : Program) (env : TyEnv) (x : Name) (t u : Ty) (p : Place) : List Stmt :=
  if t == u then [.expr (.call throwCall [.transfer p])] else
  if u == errorTy prog then [.expr (inferExpr prog (env.push (splitPlace p).1 t) .unknown (.call raiseCallee [.place p])).1] else
  let y := x ++ "$to"
  [.decl y u (convertedError? prog t u p), .expr (.call throwCall [.transfer (.var y)])]

mutual
/-- The statement `s` of the body of a `try` with the errors of its `raise`
statements made as `retargeted` says, and the types that `seen` holds then. -/
def retargetedStmt (prog : Program) (goal : Ty → Ty) (env : TyEnv) (seen : List Ty) : Stmt → Stmt × List Ty
  | .ifElse c a b =>
    if c == .call "$try" [] then
      match a with
      | [.ifElse (.call "$success" []) body more] =>
        let (more, seen) := retargeted prog goal env seen more
        let (b, seen) := retargeted prog goal env seen b
        (.ifElse c [.ifElse (.call "$success" []) body more] b, seen)
      | [.ifElse (.call "$leaving" []) body more] =>
        let (more, seen) := retargeted prog goal env seen more
        let (b, seen) := retargeted prog goal env seen b
        (.ifElse c [.ifElse (.call "$leaving" []) body more] b, seen)
      | a =>
        let (b, seen) := retargeted prog goal env seen b
        (.ifElse c a b, seen)
    else
      let seen := exprErrors prog env c ++ seen
      let (a, after) := retargeted prog goal env seen a
      let seen := if canTake c true then after else seen
      let (b, after) := retargeted prog goal env seen b
      (.ifElse c a b, if canTake c false then after else seen)
  | .whileLoop c b =>
    let (b, seen) := retargeted prog goal env (exprErrors prog env c ++ seen) b
    (.whileLoop c b, seen)
  | s => (s, stmtErrors prog env s ++ seen)

/-- The statements of the body of a `try`, where each `raise` of an error of a
type `t` makes one of the type `goal t` instead, and the types of the errors
raised so far, `seen` before them. The first error of a type in the order of the
text is made where the handler finds it. Each later `raise` moves its error
there, but not one that a cleanup has moved (`finallyTry`). A call that never returns, as in
`raise exit(1)`, is made and nothing is raised. -/
def retargeted (prog : Program) (goal : Ty → Ty) (env : TyEnv) (seen : List Ty) :
    List Stmt → List Stmt × List Ty
  | [] => ([], seen)
  | .decl x t (some v) :: .expr (.call "$throw" args) :: rest =>
    -- `raise f()` raises nothing where `f` never returns.
    if t == neverType then
      let (rest, seen) := retargeted prog goal env (exprErrors prog env v ++ seen) rest
      (.expr v :: rest, seen)
    else
    let made := .decl x t (some v)
    let here := if seen.contains t && movesLoudly prog t && !x.endsWith "$passed" then
        let y := x ++ "$moved"
        made :: .decl y t (some (.transfer (.var x))) :: raiseAs prog env x t (goal t) (.var y)
      else if goal t == t then [made, .expr (.call throwCall args)]
      else match v with
        | .transfer p => raiseAs prog env x t (goal t) p
        | _ => made :: raiseAs prog env x t (goal t) (.var x)
    let (rest, seen) := retargeted prog goal env (t :: exprErrors prog env v ++ seen) rest
    (here ++ rest, seen)
  | s :: rest =>
    let env' := match s with
      | .decl x t _ => env.push x t
      | _ => env
    let (s, seen) := retargetedStmt prog goal env seen s
    let (rest, seen) := retargeted prog goal env' seen rest
    (s :: rest, seen)
end

mutual
/-- The statement `s` of the body of a `try` without the marks of errors that it does
not raise (`mayRaiseCall`). -/
def unmarkedStmt : Stmt → List Stmt
  | .ifElse c a b => [.ifElse c (unmarked a) (unmarked b)]
  | .whileLoop c b => [.whileLoop c (unmarked b)]
  | .expr (.call "$mayRaise" _) => []
  | s => [s]

/-- The statements `ss` without such marks. -/
def unmarked : List Stmt → List Stmt
  | [] => []
  | s :: ss => unmarkedStmt s ++ unmarked ss
end

/-- The value of the current error, of the type `t`. -/
def takenError (prog : Program) (t : Ty) : Expr :=
  .call caughtCall (if t == errorTy prog then [] else [typeOperand t])

/-- What gives the variable `x` of a handler, of the type `u`, the current
error, of one of the types `ts`. Where `declares`, each type declares the
variable itself, which dies before the error that it was converted from when
nothing reads it. -/
def takeError (prog : Program) (env : TyEnv) (x : Name) (u : Ty) (declares : Bool) : List Ty → List Stmt
  | [] => []
  | t :: ts =>
    let give (e : Expr) : Stmt := if declares then .decl x u (some e) else .assign (.var x) e
    let here := if t == u then [give (takenError prog u)] else
      let y := hiddenError env
      match convertedError? prog t u (.var y) with
      | some e => [.decl y t (some (takenError prog t)), give e]
      | none => []
    if ts.isEmpty then here
    else [.ifElse (.call catchCall [typeOperand (errorKind prog t)]) here (takeError prog env x u declares ts)]

/-- The block of the handler `h`, whose error has the type `u`, which errors of
the types `ts` reach. When it is `dead`, none reaches it while others are raised,
and its variable has no value. An error that does not convert to `u` is a
mismatch. -/
def Handler.block (prog : Program) (env : TyEnv) (h : Handler) (u : Ty) (ts : List Ty) (dead : Bool) :
    List Stmt :=
  let own := u == errorTy prog && ts.all (· == u)
  if h.name.isNone && own && !dead then h.body { env with errors := { env.errors with caught := none } } else
  let x := h.name.getD ("$held" ++ toString env.vars.length)
  let body := h.body { env.push x u with errors := { env.errors with caught := some (x, u) } }
  let fits := ts.all (errorFits prog · u)
  let start := if dead then [.decl x u none]
    else if ts.all (· == u) then [.decl x u (some (takenError prog u))]
    else if fits && (ts.length == 1 || !Stmt.blockNames x body) then takeError prog env x u true ts
    else .decl x u none :: takeError prog env x u false ts
  let unfit := (ts.filter fun t => !errorFits prog t u).map fun t =>
    Stmt.expr (.call misraisedCall [typeOperand t, typeOperand u])
  unfit ++ start ++ body

/-- The `if` that chooses among handlers, each with the types of the errors
that reach it, and its block. The last one needs no test. -/
def chooseHandler (prog : Program) : List (List Ty × List Stmt) → List Stmt
  | [] => []
  | (ts, b) :: rest =>
    if rest.isEmpty then b
    else [.ifElse (.call catchCall (ts.map (typeOperand <| errorKind prog ·))) b (chooseHandler prog rest)]

/-- The `try` with the body `body`, the block `more` of its `else` and the
handlers `hs`, all in the scope of `env`. -/
def handledTry (prog : Program) (env : TyEnv) (body : List Stmt) (more : Option (List Stmt))
    (hs : List Handler) : List Stmt :=
  let hs := if hs.isEmpty then [⟨none, none, fun _ => []⟩] else hs
  let raised := distinctTypes (blockErrors prog env body)
  let owner (t : Ty) : Option Nat := hs.findIdx? fun h => h.type.all (errorFits prog t)
  let types : List (Except (Ty × Ty) Ty) := hs.mapIdx fun i h => match h.type with
    | some u => .ok u
    | none => restError prog (raised.filter (owner · == some i))
  let goal (t : Ty) : Ty := match owner t with
    | some i => match types[i]? with
      | some (.ok u) => if owner u == some i then u else t
      | _ => t
    | none => t
  let body := (retargeted prog goal env [] body).1
  let body := unmarked body
  let left := distinctTypes (blockErrors prog env body)
  let dead (ts : List Ty) := ts.isEmpty && !left.isEmpty
  let blocks := (hs.zip types).mapIdx fun i (h, type) =>
    let ts := left.filter (owner · == some i)
    match type with
    | .ok u =>
      -- A type that no value has, such as a generic struct without its parameters, needs no variable.
      let bare := u == neverType || h.name.isNone && ts.isEmpty && !validTy prog u
      (ts, h.block prog env (if bare then errorTy prog else u) ts (dead ts))
    | .error (t, u) =>
      (ts, .expr (.call noCommonCall [typeOperand t, typeOperand u]) :: h.block prog env (errorTy prog) [] false)
  let first := match more with
    | some more => [.ifElse (.call "$success" []) body more]
    | none => body
  let unhandled := raised.filter (owner · == none)
  let missing := if unhandled.isEmpty then [] else [.expr (.call unhandledCall (unhandled.map typeOperand))]
  [.ifElse (.call "$try" []) first (chooseHandler prog blocks ++ missing)]

/-- A `try` with a `finally` and no handler, whose body is `body` and cleanup
`cleanup`. An error moves on its way to the cleanup, as one that a handler
raises again. -/
def finallyTry (prog : Program) (env : TyEnv) (body cleanup : List Stmt) : Stmt :=
  let loud := (distinctTypes (blockErrors prog env body)).filter (movesLoudly prog)
  let x := "$held" ++ toString env.vars.length
  let y := hiddenError env ++ "$passed"
  let body := if loud.isEmpty || body matches [.ifElse (.call "$try" []) ..] then body
    else handledTry prog env body none (loud.map fun t => ⟨some t, some x, fun _ =>
      [.decl y t (some (.transfer (.var x))), .expr (.call throwCall [.transfer (.var y)])]⟩)
  .ifElse (.call "$finally" []) body cleanup

end MojoGrimoire.Parse
