import MojoGrimoire.Interp.Builtins

/-!
The big-step evaluation of elaborated programs.

Operands, arguments, list elements and printed values are evaluated left
to right. `MojoGrimoire.Interp.Args` describes when they are read.
Method-shaped built-in copies use the explicit-copy operation. A method
callee `S.m` takes its receiver first (#191); `and` and `or` give the
deciding operand, and `not` and `truth` destroy a temporary after testing
it (`testedResult`, #187). Every
function takes fuel, which each step spends: a run that spends it all
stops with `outOfFuel`, so every run ends, as does one whose calls nest
too deep (`nested`). The standard library's
`range`, which only `List[u](…)` takes (#121), gives the list of its
`Int`s, whose length the fuel left at the call bounds.

A strict read or destruction requires an initialized value. Conditional
cleanup of an owned slot, by a guarded drop, at return or on assignment,
skips a completely empty slot. When values are destroyed is in `MojoGrimoire.Interp.Machine`.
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
      let some sd := findStruct prog s | stuck s!"unknown struct {s}"
      match sd.deinit with
      | some body => do
        let r ← alloc v
        let _ ← runBody prog n false [("self", ⟨r, false, .struct s, false⟩)] body
      | none => fs.forM fun (_, w) => destroy prog n w
    | .list es => es.forM (destroy prog n)
    | _ => pure ()

/-- Runs a function body from the variables `env`, and gives back what it
returns: a reference when `refs` holds, for a function with an origin.
Whatever the function still owns is destroyed when it returns. A
`return` gives back the levels its steps took (`nested`). -/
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

/-- Destroys what is left of each owned variable of `env`, in the order of
their declaration. -/
def destroyOwned (prog : Program) (fuel : Nat) (env : Env) : EvalM Unit :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| env.reverse.forM fun (_, b) => do
    if b.owned then destroyRef b.ref (destroy prog n) (ifPresent := true)

/-- The reference that the place `p` names. An index is checked against the
length of the list, or, into an `Int`, which is its own one element, against
1 (#127). -/
def placeRef (prog : Program) (fuel : Nat) (env : Env) (p : Place) : EvalM Ref :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match p with
    | .var x => lookupVar env x
    | .field q f => do
      let r ← placeRef prog n env q
      pure { r with path := r.path ++ [.field f] }
    | .index q i => do
      let r ← placeRef prog n env q
      let k ← asInt (← evalExpr prog n env i)
      match ← readRef r (elements := false) with
      | .list es => do
        let j ← position es.length k
        pure { r with path := r.path ++ [.elem j] }
      | .int _ => do let _ ← position 1 k; pure r
      | _ => stuck "index into a value that is not a list"
    | .transferred q => placeRef prog n env q

/-- The value of the expression `e`. A call that returns a reference gives
the value it points to. -/
def evalExpr (prog : Program) (fuel : Nat) (env : Env) (e : Expr) : EvalM Value :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match explicitBuiltinCopy prog env e with
    | .int k => pure (.int k)
    | .bool b => pure (.bool b)
    | .str _ => stuck "a string outside print"
    | .place p | .copy p => do readRef (← placeRef prog n env p)
    | .transfer p => do take (← placeRef prog n env p)
    | .unary op a =>
      if op == .neg || a matches .place _ then do unary op (← evalExpr prog n env a)
      else do testedResult op (← evalResult prog n env a) fun v => destroy prog n v
    | .binary .and a b => evalLogic prog n env false a b [] []
    | .binary .or a b => evalLogic prog n env true a b [] []
    | .binary op a b => do
      let os := [← evalOperand prog n env a, ← evalOperand prog n env b]
      let [x, y] ← loadFirst Operand.rank (loadOperand prog n env) os | stuck "two operands"
      binary op x y
    | .list .int [e] => evalExpr prog n env e
    | .list _ es => do
      let os ← es.mapM (evalOperand prog n env)
      pure (.list (← os.mapM (loadOperand prog n env)))
    | .listInit _ [a] => evalListArg prog n env a
    | e => do (← evalResult prog n env e).read

/-- What the expression `e` gives: for a call, what it returns, which is a
reference for a call that returns one, or nothing when it is `discard`ed
(`evalCall`); for any other expression, its value. -/
def evalResult (prog : Program) (fuel : Nat) (env : Env) (e : Expr) (discard := false) :
    EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match explicitBuiltinCopy prog env e with
    | .call .. | .method .. => evalCall prog n env e [] [] [] discard
    | .temp x e => do pure (.ref (← fillTemp env x (← evalExpr prog n env e)))
    | .withDrops e pre early post => do
      let e := explicitBuiltinCopy prog env e
      if let .binary op a b := e then if op == .and || op == .or then
        return .value (← evalLogic prog n env (op == .or) a b pre (early ++ post))
      match e with
        | .call .. | .method .. => evalCall prog n env e pre early post discard
        | e => do
          let v ← evalExpr prog n env e
          dropAll prog n env (pre ++ early ++ post)
          pure (.value v)
    | e => do pure (.value (← evalExpr prog n env e))

/-- Takes the values out of the places `ps` and destroys them, in order. -/
def dropAll (prog : Program) (fuel : Nat) (env : Env) (ps : List Place) : EvalM Unit :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| ps.forM fun p => do destroyRef (← placeRef prog n env p) (destroy prog n)

/-- The operand `e`: a place, or a call that returns a reference, is
located, a subscript read late has its arguments evaluated, its getter
called once the operand is read, and any other expression is evaluated. -/
def evalOperand (prog : Program) (fuel : Nat) (env : Env) (e : Expr) : EvalM Operand :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match e with
    | .place p => do pure (.loc (← placeRef prog n env p))
    | e => match lateCall prog e with
      | some (f, args, pre, early, post) => do
        let some fd := findCallee prog f | stuck s!"unknown function {f}"
        pure (.getter fd (← evalArgs prog n env fd.params args) pre early post)
      | none => do pure (.ofResult (← evalResult prog n env e))

/-- The value of the operand `o`, once every operand of its operation has
been evaluated. -/
def loadOperand (prog : Program) (fuel : Nat) (env : Env) (o : Operand) : EvalM Value :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match o with
    | .loc r => readRef r
    | .val v => pure v
    | .getter fd args pre early post => do
      (← loadGetter prog n env fd args pre early post).read

/-- Calls the getter `fd` of a subscript read late, with the arguments
`args`, destroying `pre` once they are read, and `early` then `post` once
it is done. -/
def loadGetter (prog : Program) (fuel : Nat) (env : Env) (fd : FunDecl) (args : List Pending)
    (pre early post : List Place) : EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 2 do
    let as ← loadArgs prog n env args
    dropAll prog n env pre
    let r ← callFun prog n fd as fun _ as => do
      dropAll prog n env early
      dropMade (destroy prog n) (fun _ => pure ()) as (madeBy 0 [] args)
    dropAll prog n env post
    pure r

/-- The arguments of a call, once every argument has been evaluated: each
pending operand is read, the subscripts read late first (`loadFirst`). -/
def loadArgs (prog : Program) (fuel : Nat) (env : Env) (ps : List Pending) :
    EvalM (List Arg) :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| loadFirst Pending.rank (loadArg prog n env) ps

/-- The argument that the pending argument `p` gives once it is read. -/
def loadArg (prog : Program) (fuel : Nat) (env : Env) (p : Pending) : EvalM Arg :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match p with
    | .arg a => pure a
    | .load o | .copy o => do pure (.value (← loadOperand prog n env o))
    | .temp (.getter fd as pre early post) => do
      match ← loadGetter prog n env fd as pre early post with
      | .ref r => pure (.place r)
      | .value v => do pure (.temp (← alloc v))
    | .temp o | .literal o none => do pure (.temp (← alloc (← loadOperand prog n env o)))
    | .literal o (some x) => do pure (.place (← fillTemp env x (← loadOperand prog n env o)))

/-- `a and b`, or `a or b` when `isOr`, destroying `pre` and `post` as
`logicWith` says. -/
def evalLogic (prog : Program) (fuel : Nat) (env : Env) (isOr : Bool) (a b : Expr)
    (pre post : List Place) : EvalM Value :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 2 <|
    logicWith prog (evalOperand prog n env) (loadGetter prog n env) (callFun prog n · ·)
      (destroy prog n) (dropAll prog n env) (evalExpr prog n env) isOr a b pre post

/-- The arguments `args` passed to the parameters `params`, before the
places and returned references passed by value are read. A place passed
to a `read`, `mut` or `ref` parameter is passed by reference, except one
used by value passed `read`, and so is the reference that a call returns;
anything else is passed by value. Each argument spends a unit of fuel and
releases its level before the next. `acc` holds the prepared arguments in
reverse order. -/
def evalArgs (prog : Program) (fuel : Nat) (env : Env) (prms : List Param)
    (args : List Expr) (acc : List Pending := []) : EvalM (List Pending) :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => match prms, args with
    | prm :: tail, a :: rest => do
      let copyResult a := match n with
        | 0 => fail .outOfFuel
        | k + 1 => evalResult prog k env a
      let arg ← nested 1 <| prepareArg prog (placeRef prog n env) (evalOperand prog n env)
        (evalResult prog n env ·) copyResult prm a
      evalArgs prog n env tail rest (arg :: acc)
    | _, _ => nested 1 (pure acc.reverse)

/-- Calls the function `fd` with the arguments `args`, then runs `fin` on
what it gives back and on the arguments: what dies once it returns. -/
def callFun (prog : Program) (fuel : Nat) (fd : FunDecl) (args : List Arg)
    (fin : Result → List Arg → EvalM Unit := fun _ _ => pure ()) : EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 do
    let r ← runBody prog n fd.origin.isSome (← bindParams fd.params args) fd.body
    fin r args
    pure r

/-- Evaluates a call, a construction or a method call, destroying `pre`
once the arguments are read, before the call is made, and once it is done
`early`, then its result when it is `discard`ed, then what it made, the
last made first (`madeBy`, #199), with the hidden variables among `post`,
then the rest of `post`. -/
def evalCall (prog : Program) (fuel : Nat) (env : Env) (e : Expr) (pre early post : List Place)
    (discard : Bool) : EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 do
    let es := match e with | .call _ es | .method _ _ es => es | _ => []
    let hid := if post.isEmpty then [] else es.map fun a => (tempsIn a).filter post.contains
    let fin := fun (k : Nat) (ps : List Pending) (res : EvalM Value) (as : List Arg) => do
      dropAll prog n env early
      if discard then destroy prog n (← res)
      dropMade (destroy prog n) (dropAll prog n env [·]) as (madeBy k hid ps)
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
          let os ← args.mapM (evalOperand prog n env)
          let vs ← loadFirst (fun (o, t) => fieldRank o t) (loadOperand prog n env ·.1)
            (os.zip (sd.fields.map (·.2)))
          let v := Value.struct sd.name (sd.fields.zip vs |>.map fun ((x, _), v) => (x, v))
          dropAll prog n env pre; fin 0 [] (pure v) []
          pure (.value v)
      | none, some fd, _, _ => do
        let ps ← evalArgs prog n env fd.params args
        let as ← loadArgs prog n env ps
        dropAll prog n env pre
        callFun prog n fd as fun r as => fin 0 ps (pure r.owned) as
      | none, none, "len", [a] => do
        let v ← lenOf (evalListArg prog n env a (elements := false))
        dropAll prog n env pre; fin 0 [] (pure .none) []
        pure (.value v)
      | none, none, "range", args => do
        let vs ← loadArgs prog n env (← evalArgs prog n env (rangeParams args.length) args)
        dropAll prog n env pre; fin 0 [] (pure .none) []
        pure (.value (← rangeOf n vs))
      | none, none, "print", args =>
        printResult (evalOperand prog n env) (loadOperand prog n env) args
          (dropAll prog n env pre) (fin 0 [] (pure .none) [])
      | _, _, _, _ => stuck s!"unknown function {f}"
    | .method p m args => do
      let r ← placeRef prog n env p
      match ← readRef r (elements := false) with
      | .list _ => do
        let vs ← args.mapM (evalExpr prog n env)
        dropAll prog n env pre
        let res ← listMethodOn r m vs
        fin 0 [] (pure res.owned) []
        pure res
      | .struct s _ => do
        let some fd := (findStruct prog s).bind (findMethod · m) | stuck s!"unknown method {m}"
        let some self := fd.params.head? | stuck "a method with no self"
        let rest ← evalArgs prog n env fd.params.tail args
        let recv := if self.conv == .owned then Pending.copy (.loc r)
          else if passedByValue prog self then .load (.loc r) else .arg (.place r)
        let args ← loadArgs prog n env (recv :: rest)
        if (consumedReceiver self.conv p).isSome then let _ ← take r
        dropAll prog n env pre
        callFun prog n fd args fun r as => fin 1 rest (pure r.owned) as
      | _ => stuck "a method call on a value that is not a struct"
    | _ => stuck "not a call"
    dropAll prog n env (post.filter (!hid.flatten.contains ·))
    pure (if discard && r matches .value _ then .value .none else r)

/-- The list or `Int` that `len` reads, or the list that `List[u](e)`
copies: a place or a returned reference, read where it is, or a value,
then destroyed. -/
def evalListArg (prog : Program) (fuel : Nat) (env : Env) (a : Expr) (elements := true) : EvalM Value :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match a with
    | .place p => do readRef (← placeRef prog n env p) elements
    | a => do
      match ← evalResult prog n env a with
      | .ref r => readRef r elements
      | .value v => do
        destroy prog n v
        pure v

/-- The reference that `e` names, for a `ref` binding or the `return` of a
function with an origin: a place, or a call that returns a reference. -/
def evalRef (prog : Program) (fuel : Nat) (env : Env) (e : Expr) : EvalM Ref :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match e with
    | .place p => placeRef prog n env p
    | e => do
      let .ref r ← evalResult prog n env e | stuck "a call that returns no reference"
      pure r

/-- Runs the statement `s` of a function that returns a reference when
`refs` holds, and gives the variables in scope after it. -/
def execStmt (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) (s : Stmt) :
    EvalM Env :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match s with
    | .pass => pure env
    | .decl x t init => do
      let v ← match init with
        | some e => evalExpr prog n env e
        | none => blankOf prog n t
      pure ((x, ⟨← alloc v, true, t, false⟩) :: env)
    | .refDecl x e => do pure ((x, ⟨← evalRef prog n env e, false, refTy prog env e, true⟩) :: env)
    | .assign p e => do
      let (v, r) ← assignTo prog env (placeRef prog n env) (evalOperand prog n env)
        (loadOperand prog n env) (evalExpr prog n env) p e
      let old ← inspectRef r
      writeRef r v
      unless old.empty do destroy prog n old
      pure env
    | .expr e => do
      destroy prog n (← (← evalResult prog n env e true).read)
      pure env
    | .discard e => do
      discardWith (placeRef prog n env) (evalResult prog n env) (destroy prog n) e
      pure env
    | .print args => printStmt (evalOperand prog n env) (loadOperand prog n env) env args
    | .ifElse c a b => do
      let blk := if ← asBool (← evalExpr prog n env c) then a else b
      let _ ← nested 1 (execBlock prog n refs env blk)
      pure env
    | .whileLoop c body => nested 1 do
      -- This statement has spent the first iteration's unit of fuel.
      if ← asBool (← evalExpr prog n env c) then
        let _ ← execBlock prog n refs env body
        execWhile prog n refs env c body
      else pure env
    | .ret value => do
      let r ← match value with
        | none => pure (Result.value .none)
        | some e =>
          if refs then do pure (Result.ref (← evalRef prog n env e))
          else evalReturn prog n env e
      destroyOwned prog n env
      throw (.returned r)
    | .dropIfPresent p => do
      destroyRef (← placeRef prog n env p) (destroy prog n) (ifPresent := true)
      pure env
    | .drop p => do
      dropAll prog n env [p]
      pure env

/-- What `return e` gives back in a function that returns a value: `return
x` of a variable the function owns moves it out, and any other expression
is evaluated. -/
def evalReturn (prog : Program) (fuel : Nat) (env : Env) (e : Expr) : EvalM Result :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => nested 1 <| match e with
    | .place (.var x) => do
      let some b := env.lookup x | stuck s!"unknown variable {x}"
      pure (.value (← if b.owned then take b.ref else readRef b.ref))
    | e => do pure (.value (← evalExpr prog n env e))

/-- Runs `while c: body` until `c` fails, each iteration in a scope of its
own, at the levels of the `while` statement. -/
def execWhile (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) (c : Expr)
    (body : List Stmt) : EvalM Env :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => do
    if ← asBool (← evalExpr prog n env c) then
      let _ ← execBlock prog n refs env body
      execWhile prog n refs env c body
    else pure env

/-- Runs the statements of a block in order. -/
def execBlock (prog : Program) (fuel : Nat) (refs : Bool) (env : Env) (b : List Stmt) :
    EvalM Env :=
  match fuel with
  | 0 => fail .outOfFuel
  | n + 1 => match b with
    | [] => pure env
    | s :: rest => do execBlock prog n refs (← execStmt prog n refs env s) rest
end

end MojoGrimoire.Interp
