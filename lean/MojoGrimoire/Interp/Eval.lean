import MojoGrimoire.Interp.Builtins
import MojoGrimoire.Interp.Invert
import MojoGrimoire.Interp.ListMethods
import MojoGrimoire.Interp.Assign
import MojoGrimoire.Interp.Release
import MojoGrimoire.Interp.Thunk

/-!
The big-step evaluation of elaborated programs.

A method callee `S.m` takes its receiver first (#191); `and`/`or`
give the deciding operand, and `not`/`truth` destroy a temporary once
tested (`testedResult`, #187). Evaluation order and fuel:
`docs/decisions/semantics-interpreter.md`.

-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- Destroys the live value `v`, charging depth as it descends. -/
def destroy (prog : Program) (fuel : Nat) (v : Value) : EvalM Unit :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => if v.empty then stuck "destroying an uninitialized value" else nested 3 do
    match v with
    | .struct s fs => do
      unless v.initialized do stuck s!"destroying a partly built {s}"
      let some sd := dataStruct prog s | stuck s!"unknown struct {s}"
      match sd.deinit with
      | some body => do
        let r ← alloc v
        let _ ← runBody prog n false [("self", ⟨r, false, .struct s, false⟩)] body
      | none => fs.forM fun (_, w) => destroy prog n w
    | .list es _ => es.forM (destroy prog n)
    | _ => pure ()

/-- Runs a body from `env`; `refs` gives a reference, and a `return` its levels. -/
def runBody (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) (body : List Stmt) :
    EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => do
    let d := (← get).depth
    tryCatch (nested 1 do
      let env' ← execBlock prog n refs env body
      destroyOwned prog n env'
      pure (.value .none)) fun
      | .returned r => do modify ({ · with depth := d }); pure r
      | e => throw e

/-- Destroys each owned variable's remainder in `env`, in order. -/
def destroyOwned (prog : Program) (fuel : Nat) (env : Env) : EvalM Unit :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| env.reverse.forM fun (_, b) => do
    if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true)

/-- What `p` gives: a location, or the computed element of a range. -/
def placeResult (prog : Program) (fuel : Nat) (env : Env) (p : Place) : EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <|
    placePart prog env (placeResult prog n env) (evalExpr prog n env) (evalResult prog n env) p

/-- The reference that `p` names, its index checked (#127). Only
a reference consumer needs a cell for a computed element. -/
def placeRef (prog : Program) (fuel : Nat) (env : Env) (p : Place) : EvalM Ref :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 do
    let r ← placePart prog env (placeResult prog n env) (evalExpr prog n env) (evalResult prog n env) p
    r.location

/-- The value of `e`; a call returning a reference gives its target. A
literal that initializes a value, `standing`, builds the literals among
its elements in their turn (`standingOperand`, #1397). -/
def evalExpr (prog : Program) (fuel : Nat) (env : Env) (e : Expr) (standing := false) :
    EvalM Value :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match explicitBuiltinCopy prog env e with
    | .int k => pure (.intLit k)
    | .bool b => pure (.bool b)
    | .str t => pure (.string t)
    | .place p | .copy p => do (← placeResult prog n env p).read
    | .transfer p => do take (← placeRef prog n env p)
    | .unary .invert a => do
      invertedResult prog (callFun prog n · ·) (destroy prog n) (← evalResult prog n env a)
    | .unary op a =>
      if op == .neg || a matches .place _ then do unary op (← evalExpr prog n env a)
      else do testedResult op (← evalResult prog n env a) fun v => destroy prog n v
    | .binary .and a b => evalLogic prog n env false a b [] []
    | .binary .or a b => evalLogic prog n env true a b [] []
    | .binary op a b => do
      let x ← evalOperand prog n env a
      let y ← evalOperand prog n env b
      let (x, y) ← loadPair (loadGetter prog n env) (loadOperand prog n env)
        (a matches .list .. | .withDrops (.list ..) ..) x y
      binary op x y
    | .list .int [e] => evalExpr prog n env e
    | .list t es => do
      let os ← es.mapM (evalOperand prog n env · (standing && (t matches .list _ | .array ..)))
      literalValue (loadOperand prog n env) os
    | .listInit _ [a] => listSource n (evalListArg prog n env ·) a
    | .funRef f => pure (.fn f)
    | e => do (← evalResult prog n env e (standing := standing)).read

/-- What `e` gives: a call's return (a reference for one), or its value,
where a literal may be `standing` (`evalExpr`). -/
def evalResult (prog : Program) (fuel : Nat) (env : Env) (e : Expr) (discard := false)
    (standing := false) : EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match explicitBuiltinCopy prog env e with
    | .call .. | .method .. | .callValue .. => evalCall prog n env e [] [] [] discard
    | .temp x e => do pure (.ref (← fillTemp env x (← evalExpr prog n env e)))
    | .withDrops e pre early post => do
      let e := explicitBuiltinCopy prog env e
      if let .binary op a b := e then if op == .and || op == .or then
        return .value (← evalLogic prog n env (op == .or) a b pre (early ++ post))
      match e with
        | .call .. | .method .. | .callValue .. => evalCall prog n env e pre early post discard
        | e =>
          let locate (p : Place) : EvalM (EvalM Value) := do pure (← placeResult prog n env p).read
          evalReleased (evalExpr prog n env · standing) locate (dropAll prog n env) e pre early post
    | e => do pure (.value (← evalExpr prog n env e standing))

/-- Takes and destroys the values in the places `ps`, in order. -/
def dropAll (prog : Program) (fuel : Nat) (env : Env) (ps : List Place) : EvalM Unit :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| ps.forM fun p => do destroyRef (← placeRef prog n env p) (destroy prog n)

/-- The operand `e`, located or evaluated as `Operand` says. A literal `standing` is built here
(`standingOperand`), and an element of an `Int` read (`lateElem`). -/
def evalOperand (prog : Program) (fuel : Nat) (env : Env) (e : Expr) (standing := false) :
    EvalM Operand :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match lateElem prog env e with
    | some (q, i, pre, early, post) => do
      let o := .intElem (← intElemBase prog env (placeResult prog n env) (evalOperand prog n env) q)
        (← evalOperand prog n env i) pre early post
      standingOperand standing (loadOperand prog n env) o
    | none => match e with
    | .place p => do pure (.ofResult (← placeResult prog n env p))
    | .list .int [e] => do standingOperand standing (loadOperand prog n env) (← evalOperand prog n env e)
    | .transfer p => do pure (.moved (← placeRef prog n env p))
    | e => match lateCall prog e with
      | some (f, args, pre, early, post) => do
        let some fd := findCallee prog f | stuck s!"unknown function {f}"
        pure (.getter fd (← evalArgs prog n env fd.params args [] f) pre early post)
      | none => match e with
        | .withDrops (.list .int _) .. => do pure (.ofResult (← evalResult prog n env e))
        | .list _ es => do
          standingOperand standing (loadOperand prog n env)
            (.literal (← es.mapM (evalOperand prog n env · standing)) [])
        | .withDrops (.list _ es) pre early post => do
          standingOperand standing (loadOperand prog n env)
            (.literal (← es.mapM (evalOperand prog n env · standing)) (pre ++ early ++ post))
        | e => do pure (.ofResult (← evalResult prog n env e))

/-- The value of operand `o`; a literal is built here, and its element places die here. -/
def loadOperand (prog : Program) (fuel : Nat) (env : Env) (o : Operand) : EvalM Value :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match o with
    | .loc r => readRef r
    | .val v => pure v
    | .literal os drops => do
      let v ← literalValue (loadOperand prog n env) os
      dropAll prog n env drops
      pure v
    | .moved r => take r
    | .getter fd args pre early post => do
      (← loadGetter prog n env fd args pre early post).read
    | .intElem b i pre early post => loadElem (loadOperand prog n env) (dropAll prog n env) b i pre early post

/-- Calls the getter `fd` of a late subscript, releasing `pre`, `early` and `post`, also if it raises. -/
def loadGetter (prog : Program) (fuel : Nat) (env : Env) (fd : FunDecl) (args : List Pending)
    (pre early post : List Place) : EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 2 do
    let as ← loadArgs prog n env args
    dropAll prog n env pre
    let r ← releasing (dropAll prog n env (early ++ post)) <| callFun prog n fd as fun _ as => do
      dropAll prog n env early
      dropMade (destroy prog n) (fun _ => pure ()) as (madeBy 0 [] args)
    dropAll prog n env post
    pure r

/-- The arguments of a call read (`loadPending`). -/
def loadArgs (prog : Program) (fuel : Nat) (env : Env) (ps : List Pending)
    (reflected := false) : EvalM (List Arg) :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| loadPending (loadArg prog n env) (destroy prog n) ps reflected (loadGetter prog n env)

/-- The argument that the pending argument `p` gives once it is read. -/
def loadArg (prog : Program) (fuel : Nat) (env : Env) (p : Pending) : EvalM Arg :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <|
    loadArgWith env (loadOperand prog n env) (loadGetter prog n env) (dropAll prog n env)
      (placeRef prog n env) p

/-- `a and b`, or `a or b` when `isOr`, destroying `pre` and `post` as `logicWith` says. -/
def evalLogic (prog : Program) (fuel : Nat) (env : Env) (isOr : Bool) (a b : Expr)
    (pre post : List Place) : EvalM Value :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 2 <|
    logicWith prog (evalOperand prog n env) (loadOperand prog n env) (loadGetter prog n env)
      (callFun prog n · ·) (destroy prog n) (dropAll prog n env) (evalExpr prog n env) isOr a b
      pre post

/-- The arguments `args` of `callee` for `params` (`prepareCallArg`), in reverse order in `acc`; each spends a unit. -/
def evalArgs (prog : Program) (fuel : Nat) (env : Env) (prms : List Param)
    (args : List Expr) (acc : List Pending := []) (callee : Name := "") : EvalM (List Pending) :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => match prms, args with
    | prm :: tail, a :: rest => do
      let copyResult a := match n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a
      let arg ← nested 1 <| prepareCallArg prog env callee rest (placeRef prog n env)
        (evalExpr prog n env · true) (evalOperand prog n env) (evalResult prog n env ·) copyResult
        (loadArg prog n env) acc (destroy prog n) prm a
      evalArgs prog n env tail rest (arg :: acc) callee
    | _, _ => nested 1 (pure acc.reverse)

/-- Calls `fd` with `args`, then `fin` on its result and arguments; if it
raises, the temporaries of subscripts read late passed `mut` die
(`releasingBacks`). -/
def callFun (prog : Program) (fuel : Nat) (fd : FunDecl) (args : List Arg)
    (fin : Result → List Arg → EvalM Unit := fun _ _ => pure ()) : EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| releasingBacks (destroy prog n) args do
    let bound ← bindParams prog n fd.params args
    let r ← outResult prog fd bound (← runBody prog n fd.origin.isSome bound fd.body)
    fin r args
    pure r.narrow

/-- Evaluates a call, construction or method call, releasing what it made (`madeBy`, #199). -/
def evalCall (prog : Program) (fuel : Nat) (env : Env) (e : Expr) (pre early post : List Place)
    (discard : Bool) : EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 do
    let hid := callTemps e post
    let (late, due) := lateDrops (writesBack prog env e) (post.filter (!hid.flatten.contains ·))
    let fin := finishCall (destroy prog n) (dropAll prog n env) early late discard hid
    let load := fun ps es => evalArgs prog n env ps es >>= loadArgs prog n env
    let (ev, ld, get) := (evalOperand prog n env, loadOperand prog n env, loadGetter prog n env)
    let finishValue (v : Value) : EvalM Result := do
      dropAll prog n env pre
      fin 0 [] (pure v) []
      pure (.value v)
    let r ← match e with
    | .call f args =>
      match findStruct prog f, findCallee prog f, f, args with
      | some sd, _, _, _ => do
        match sd.init with
        | some fd => do
          let self ← alloc (← emptyStruct prog n sd)
          let ps ← evalArgs prog n env fd.params.tail args
          let rest ← loadArgs prog n env ps
          dropAll prog n env pre
          let _ ← callFun prog n (initReturns fd) (.place self :: rest) fun _ as => fin 1 ps (take self) as
          pure (.value (← if discard then pure .none else readRef self))
        | none => do
          let v ← fieldwiseValue prog sd ev ld (destroy prog n) args get
          finishValue v
      | none, some fd, _, _ => do
        let ps ← evalArgs prog n env (callParams fd args) args [] f
        let as ← loadArgs prog n env ps (reflectedCallee f)
        dropAll prog n env pre
        callFun prog n fd as fun r as => fin 0 ps (pure r.owned) as
      | none, none, "print", args | none, none, "String", args =>
        writingResult f ev ld args (dropAll prog n env pre) (fin 0 []) get
      | none, none, _, _ =>
        builtinResult n env f args (evalRef prog n env) (evalListArg prog n env · false)
          (evalArgs prog n env) (loadArgs prog n env) (dropAll prog n env pre) (fin 0)
    | .method p m args => do
      let source := listSource n (evalListArg prog n env ·)
      if let some v ← builtinMethod prog env (placeRef prog n env) load source p m args then
        finishValue v
      else
      let r ← placeRef prog n env p
      if seqMethodCall prog env p m then do
        let res ← seqMethodValue r (placeRef prog n env) (evalExpr prog n env) m args
        dropAll prog n env pre
        fin 0 [] (pure res.owned) []
        pure res
      else
      let equal := elementsEqual prog (callFun prog n · ·) n
      match ← readRef r (elements := false) with
      | .list .. | .listIter .. =>
        listCall (equal false) (placeTy prog env p) ev (loadResult ld get) (destroy prog n)
          (dropAll prog n env pre) (fin 0 [] · []) n r m args
      | .struct s _ => do
        if m == fieldEquality then
          compareFields prog (equal true) r (sideOf (placeRef prog n env) (evalExpr prog n env)) args (dropAll prog n env pre) (fin 0 [] · [])
        else
        let some fd := (findStruct prog s).bind (findMethod · m) | stuck s!"unknown method {m}"
        let some (self, ps) := methodParams fd args | stuck "a method with no self"
        let rest ← evalArgs prog n env ps args
        let args ← loadArgs prog n env (receiverPending prog fd self p r :: rest)
        dropAll prog n env pre
        callFun prog n fd args fun r as => fin 1 rest (pure r.owned) as
      | _ => stuck "a method call on a value that is not a struct"
    | .callValue t c args =>
      callValueWith prog (evalArgs prog n env) (loadArgs prog n env)
        (dropAll prog n env pre) (callFun prog n · · ·) (destroy prog n)
        (fin 0) t c args
    | _ => stuck "not a call"
    dropAll prog n env due
    pure (if discard && r matches .value _ then .value .none else r)

/-- The value that `len` reads or the iterable that supplies the elements
of a new list. -/
def evalListArg (prog : Program) (fuel : Nat) (env : Env) (a : Expr) (elements := true) : EvalM Value :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match a with
    | .place p => do (← placeResult prog n env p).read elements
    | a => do
      match ← evalResult prog n env a with
      | .ref r => readRef r elements
      | .value v => do
        destroy prog n v
        pure v

/-- The reference that `e` names for a `ref` binding or an origin `return`. -/
def evalRef (prog : Program) (fuel : Nat) (env : Env) (e : Expr) : EvalM Ref :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match e with
    | .place p => placeRef prog n env p
    | e => do
      let .ref r ← evalResult prog n env e | stuck "a call that returns no reference"
      pure r

/-- Runs statement `s` of a reference-returning function when `refs` holds. -/
def execStmt (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) (s : Stmt) :
    EvalM Env :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match s with
    | .pass => pure env
    | .decl x t init =>
      if x == "_" then discardDeclWith (placeResult prog n env) (evalResult prog n env · false true) (destroy prog n) env init
      else declareWith (evalExpr prog n env · true) (blankOf prog n t) env x t init
    | .refDecl x e => do pure ((x, ⟨← evalRef prog n env e, false, refTy prog env e, true⟩) :: env)
    | .assign p e => do
      assignTo prog env (placeRef prog n env) (evalOperand prog n env)
        (loadOperand prog n env) (evalExpr prog n env) (evalExpr prog n env · true)
        (loadGetter prog n env) (storeInto (destroy prog n)) p e
      pure env
    | .expr e => match e with
      | .place p | .transfer p => do let _ ← placeResult prog n env p; pure env
      | e => do destroy prog n (← evalResult prog n env e true).owned; pure env
    | .discard e => do
      discardWith (placeResult prog n env) (evalResult prog n env) (destroy prog n) e
      pure env
    | .print args => printStmt (evalOperand prog n env) (loadOperand prog n env) env args
      (loadGetter prog n env)
    | .ifElse c a b => runBranches env (evalExpr prog n env) (execBlock prog n refs) c a b
    | .whileLoop c body => nested 1 do
      -- This statement spent the first iteration's unit of fuel.
      loopTest env (evalExpr prog n env c) (execBlock prog n refs env body)
        (execWhile prog n refs env c body)
    | .ret value => do
      let r ← match value with
        | none => pure (Result.value .none)
        | some e =>
          if refs then do pure (Result.ref (← evalRef prog n env e))
          else evalReturn prog n env e
      throw (.returned r)
    | .loopExit k => throw (.exited k)
    | .dropIfPresent p => do
      destroyRef (← placeRef prog n env p) (destroy prog n) (ifPresent := true)
      pure env
    | .drop p => do
      dropAll prog n env [p]
      pure env

/-- What `return e` gives in a value-returning function; an owned `x` moves. -/
def evalReturn (prog : Program) (fuel : Nat) (env : Env) (e : Expr) : EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match e with
    | .place (.var x) => do
      let some b := env.lookup x | stuck s!"unknown variable {x}"
      pure (.value (← if b.owned then take b.ref else readRef b.ref))
    | e => do pure (.value (← evalExpr prog n env e true))

/-- Runs `while c: body` until `c` fails, each iteration in its own scope
(`loopTest`). -/
def execWhile (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) (c : Expr)
    (body : List Stmt) : EvalM Env :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 =>
    loopTest env (evalExpr prog n env c) (execBlock prog n refs env body)
      (execWhile prog n refs env c body)

/-- Runs a block's statements in order. -/
def execBlock (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) (b : List Stmt) :
    EvalM Env :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => match b with
    | [] => pure env
    | s :: rest => do
      let more ← unwindStep env (destroyOwned prog n) (execStmt prog n refs env s)
      execBlock prog n refs more rest
end

end MojoGrimoire.Interp
