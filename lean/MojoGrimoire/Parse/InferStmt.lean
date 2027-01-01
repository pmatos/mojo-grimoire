import MojoGrimoire.Parse.BareTypes
import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Parse.Shadows
import MojoGrimoire.Parse.Loops
import MojoGrimoire.Parse.WriteTargets
import MojoGrimoire.Parse.StandingLiterals
import MojoGrimoire.Parse.StoreTargets
import MojoGrimoire.Parse.RefValues
import MojoGrimoire.Parse.TextLoops
import MojoGrimoire.Parse.UnkeptRefs

/-!
Type inference for a statement that holds no block: the type of a variable
declared as `var x = e`, and what each other statement expects of its
values.

A variable takes the type of its initial value, `None` for a call that
returns nothing (#131), unless it declares one. A literal there is
expected to have the declared type of its variable, the type of the
place it is assigned to, or the function's result when it is returned.
A `ref` binding, and a function that returns a reference, keep a place as
it is (`inferTarget`), so a subscript of a user struct there is not read
through its getter (#198), unless the getter returns a reference and
the struct has no setter: the binding binds that reference (#1594).
A range subscript produces a value even here
(#239). A `ref` binding of a value holds it in a temporary of its own
(`valueTemporary`, #1594). Binding `ref r = p^` borrows the transfer:
`p` must be transferable, but stays live for use through `r` or `p`
(#102). `q[i] = v` on a struct that declares
`__getitem__` and `__setitem__` calls the setter, and its value is read
as it is evaluated (`eagerValue`, #191). The `print` statement is a call
of a variable named `print` whose struct type declares `__call__`, and,
with no variable of that name in scope, a call of the program's own
struct or function named `print`, which hides the standard library's
(#244). The value of `_ = p^` is the place `p^`, which the compiler
checks as a transfer but does not move, and `_ = print(…)` is read as
`print(…)` on a line of its own: the `print` statement, whose value is
`None`, or a call, whose value is discarded (#250). The value of the typed
discard `_: T = e` is inferred with `T` expected, and its `p^` is the place
too; it puts no `_` in scope (#401). The condition of an
`if` or a loop that is an `Int` or a list is tested by its `__bool__`
(`inferCond`, #187).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The variable that holds a value of which the compile-time pass asks the
type (`MojoGrimoire.Comptime.typeWhere`). -/
def askedVariable : Name := "$value"

/-- Infers inside the expression `e`, expected to have the type `exp`, that
a `ref` binds or a function that returns a reference returns. A subscript
of a user struct stays a place. A range subscript gives a fresh value. -/
def inferTarget (prog : Program) (env : TyEnv) (exp : Ty) (e : Expr) : Expr × Option Ty :=
  match e with
  | .place (.var x) => shownView (nameValue prog env x)
  | .place p => let q := inferPlace prog env p; shownView (q.read, q.ty)
  | e => inferExpr prog env exp e

/-- Infers inside the condition `c` of an `if` or a loop, which tests a
struct that declares `__bool__` with it, or an `Int` or a list, and
borrows a transfer of an `Int` or a list (`truthTest`, #187, #361). A struct
condition is the call that the compiler makes, so a `deinit self` takes
a copy or a transfer as any call does. -/
def inferCond (prog : Program) (env : TyEnv) (c : Expr) : Expr :=
  truthTest prog (inferExpr prog env .unknown c)

/-- The call `S.__setitem__(q, i, v)` that a program writes, as the method
call `q.__setitem__(i, v)`: only `q[i] = v` types `v` against what the
getter gives, and that assignment is the call of the setter by name. -/
def writtenSetter (prog : Program) (env : TyEnv) : Expr → Expr
  | .call f (.place q :: args) =>
    match calleeMethod f with
    | some (s, "__setitem__", false) =>
      if (calleeTurns f).1.isEmpty && (inferPlace prog env q).ty == some (.struct s) then .method q "__setitem__" args
      else .call f (.place q :: args)
    | _ => .call f (.place q :: args)
  | e => e

/-- Infers inside `print(args)`: a call of the `__call__` of a variable
named `print` whose struct declares one (#191), with no variable of that
name in scope a call of the program's own struct or function named
`print` (#244), and otherwise the `print` statement, which borrows each
bare transfer just like a built-in `print` used as a value (#84). -/
def inferPrint (prog : Program) (env : TyEnv) (args : List Expr) : Stmt :=
  match callableCall? prog (inferArgs prog env · args) (.place (.var "print")) (env.lookup "print") with
  | some r => .expr r.1
  | none =>
    if (env.lookup "print").isNone && !builtinPrint prog then
      .expr (inferExpr prog env .unknown (.call "print" args)).1
    else
      let typed := inferList prog env [] args
      .print (if (env.lookup "print").isSome then typed.map (·.1) else env.printArgs prog typed)

/-- The statement that a change of the place `p` is when it is the name that a
loop gives to a view (#1820): the name may not change, whatever the value is. -/
def TyEnv.viewNameChange? (env : TyEnv) : Place → Option Stmt
  | .var x => if env.loopViews.contains x then some (.decl x (indexErrorType (.immutablePlace (.var x))) none) else none
  | _ => none

/-- Infer a statement without a nested block, including statements
created for a write destination. The result type of the function is
`result`. Return the types in scope after the statement. A stand-alone call of an
array's `unsafe_get` discards its returned reference without copying the
element (#912). -/
def inferSimpleStmt (prog : Program) (result : Ty) (env : TyEnv) :
    Stmt → Stmt × TyEnv
  | .decl "_" t init =>
    let t := env.collectionType prog false t
    (.decl "_" t (init.map fun e =>
      borrowedTransfer (standing prog t e (inferExpr prog env t e).1)), env)
  | .decl x t init =>
    let written := resolveOrigins prog env.located (env.collectionType prog false t)
    let (t, init) := bareDecl prog (inferExpr prog env .unknown) written init
    let bareList := isBareType prog written
    let bare := t == .struct "Optional" && builtinName prog "Optional"
    let t := match t with
      | .struct s => ((pointerNames.lookup s).filter fun _ => builtinName prog s).elim t
          fun k => .listIter .unknown (.pointer k .open)
      | t => t
    let init' := init.map fun raw =>
      let r := boundLiteral t raw (env.iteratorValue prog (inferExpr prog env t raw))
      let r := if (r.2 matches some (.list (.listIter _ (.view _))) | some (.array (.listIter _ (.view _)) _)) && x != askedVariable then
        env.heldElement prog r else r
      (raw, if bare then bareOptional (env.heldElement prog r) else if t == .unknown then env.anyView prog r else r)
    let t := if t == .struct "Tuple" && init'.any (·.2.2.any isTupleTy) ||
        bare && init'.any (·.2.2.any isOptionalTy) then .unknown else t
    let made := init'.bind fun (_, e, u) => materialized e u
    let t' := if t == .unknown || t == .list textSpan && bareList then made.getD .unknown else (made.map (fillPointer t)).getD t
    match init' with
    | some (raw, e, _) =>
      if (borrowedIterator t' || isView t' && !(e matches .place _)) && x != askedVariable then
        let e := if isView t' && !borrowedIterator t' then e else iteratorOrigin false e
        let e := if (t matches .listIter _ (.view .reading)) && !isTextSpan t then readingView e else e
        let fixed := if isView t' && env.mutableAt prog e then env.fixed else x :: env.fixed
        (.refDecl x e, TyEnv.locate prog { env.push x t' with fixed } (.refDecl x e))
      else (.decl x t' (some (standing prog t raw e)), (env.push x t').sameElement x raw)
    | none => (.decl x t' none, env.push x t')
  | .refDecl x e =>
    let (written, e) := typedRef e
    let written := written.map (env.collectionType prog false)
    if let some (t, e) := convertedRef prog (inferExpr prog env) written e then
      (.decl x t (some e), { env with localRefs := x :: env.localRefs }.push x t) else
    if let some (t, e) := misfitRef prog (inferExpr prog env .unknown) written e then
      (.decl x t (some e), env.push x t) else
    -- A subscript of a struct binds what the getter gives, as a call of it
    -- does: the reference that it returns, or a value (#1594, #1599, #2047).
    -- A hidden name keeps the place, whose getter is called later.
    let e : Expr := match e with
      | .place (.index q i) =>
        if getsReference prog env q i || getterSubscript prog env (.index q i) && !x.startsWith "$" then
          .method q (getterOf i) (indexValues i)
        else e
      | e => e
    -- A view that a place holds stays that place, which the reference may assign.
    let bound : Expr × Option Ty := match e with
      | .place p =>
        let q := inferPlace prog env p
        if q.ty.any isHeldView then (q.read, q.ty) else inferTarget prog env .unknown e
      | .method _ "$seen" _ => inferTarget prog env .unknown e
      | e => match inferTarget prog env .unknown e with
        | r@(.method (.deref _ c) m [], _) =>
          if m == heldShown && env.refResult prog c then (c, (exprTyAt prog env.located c).orElse fun _ => r.2) else r
        | r => r
    let (e', t) := bound
    -- A literal binds a String temporary, and its explicit copy a
    -- literal one, as a variable does (`materialized`, #238).
    let literal := t matches some (.str _)
    let t := materialized e' t
    let e' := borrowedTransfer e'
    -- A search result, a copied range, iter(r) and either way of
    -- taking an element have fresh mutable storage. Binding the result
    -- of r.__iter__() directly still fails. Any other value, a copy or
    -- a call's result, is held as a temporary too (`valueTemporary`,
    -- #124, #1594). None of them is a place that a loop can assign to.
    let fresh := if x.startsWith placeName then none else if literal || env.stringTemporary prog e' t || env.valueTemporary prog e' t
      then t else match e' with
      | .call f [_] =>
        if (env.lookup f).isNone && builtinIteration prog f then t else none
      | .method p "__next__" [] =>
        if ((env.placeTy prog p).bind rangeType?).isSome then t else none
      | .method p m _ =>
        if m == "$next" then t else if searchResult (env.placeTy prog p) m
        then some Ty.int else none
      | .copy _ => t.filter fun u => (rangeType? u).isSome
      | _ => none
    -- In a type annotation the name still denotes a local reference (#193).
    let binding := { env with localRefs := x :: env.localRefs }
    if let some u := fresh then (.decl x u (some e'), binding.push x u) else
    let mutable : Bool := match e' with
      | .place p =>
        let y := (splitPlace p).1
        let free : Bool := ((targetCall p).map fun c => env.mutableAt prog c.2).getD (!env.fixed.contains y)
        mutableBinding p free (env.counters.contains y)
      | e' => env.mutableAt prog e'
    let fixed := if mutable then env.fixed else x :: env.fixed
    -- A view that a slice gives is a value, whose place is a temporary
    -- that no name may refer to (#1225).
    let e' := if t.any isView && !(e' matches .place _) && !x.startsWith "$" then .place (.deref ("$refView" ++ x) e') else e'
    (.refDecl x e', (TyEnv.locate prog { binding.push x (t.getD .unknown) with fixed } (.refDecl x e')).sameElement x e')
  | .assign (.index q i) e =>
    if env.namesMember prog q && (inferPlace prog env q).ty.all (fun t => (typeValueOf? t).isSome) then (.assign (.index q i) (inferExpr prog env .unknown e).1, env) else
    let ⟨q', qt, _⟩ := (inferPlace prog env q).shown
    let given := ((indices? i).getD (indexValues i)) ++ [e]
    let several := if (declaredMethod prog qt (getterOf i)).isNone then none else
      env.setterCall prog q' qt i (Thunk.mk fun _ => inferList prog env [] given) (inferArgs prog env · given)
    let bound := match i with | .call f _ => isBoundIndices f | _ => false
    let misread := if bound || (attribute? i).isSome || (indices? i).isSome then none else match qt with
      | some (.struct s) => misread? prog env s (indexCallees prog s "__getitem__") q [i]
      | _ => none
    if let some read := misread.filter fun _ => (declaredMethod prog qt "__setitem__").isSome then
      (.expr (inferExpr prog env .unknown read).1, env) else
    -- The value must be one that the getter gives, before a setter takes it (#2047).
    let unread : Option Stmt := do
      let .call f _ ← several | none
      let u ← if isNoMatchName f then
        (inferExpr prog env .unknown (.place (.index q i))).2 else none
      let (e', t) := inferExpr prog env u e
      if t.isNone || t == some u then none else some (.decl "_" u (some e'))
    if let some st := unread then (st, env) else
    if let some call := several then (.expr call, env) else
    match declaredMethod prog qt (getterOf i), declaredMethod prog qt (setterOf i) with
    | some (_, gd), some (s, fd) =>
      let args := match severalIndices i, inferArgs prog env fd.params.tail (indexValues i ++ [e]) with
        | true, args =>
          args.dropLast ++ (args.getLast?.map fun e' =>
            eagerValue prog (standing prog (fd.params.getLast?.elim .unknown (·.ty)) e e')).toList
        | _, [i', e'] =>
          let e' := setterValue fd.params.getLast? e e' (inferExpr prog env · e)
          [env.storedIndex prog (otherParam gd) fd.params[1]? i i' (inferExpr prog env · i), eagerValue prog (standing prog (fd.params.getLast?.elim .unknown (·.ty)) e e')]
        | _, args => args
      (.expr (.call (methodCallee s fd.name) (.place q' :: args)), env)
    | getter, _ =>
      let ⟨p', t, _⟩ := env.rangeRead prog q' qt fun exp => match i, getter with
        | .call f args, some (_, gd) =>
          if isBoundIndices f then .call f (inferArgs prog env gd.params.tail args)
          else placeIndex (intIndex exp (inferExpr prog env exp i) qt)
        | _, _ => placeIndex (intIndex exp (inferExpr prog env exp i) qt)
      let value := standing prog (t.getD .unknown) e (inferExpr prog env (t.getD .unknown) e).1
      (.assign p' (if qt.any (·.isNum) then keptLiteral e value else value), env)
  | .assign p e =>
    if let some s := env.viewNameChange? p <|> viewPartChange? (inferPlace prog env) (inferExpr prog env) p e then (s, env) else
    if env.namesMember prog p then (.assign p (inferExpr prog env .unknown e).1, env) else
    let ⟨p', t, _⟩ := inferPlace prog env p
    let (a, rhs) := boundLiteral (t.getD .unknown) e (env.iteratorValue prog (inferExpr prog env (t.getD .unknown) e))
    let value := if t.any borrowedIterator && rhs == t then iteratorOrigin false a
      else standing prog (t.getD .unknown) e a
    (.assign p' (env.storedHeld p (if t.any isView then convertedView e value else value) rhs), env)
  | .expr (.call f [.place p, e]) =>
    match augOps.find? (·.1 == f) with
    | some (_, op) =>
      if let some s := env.viewNameChange? p <|>
        viewPartChange? (inferPlace prog env) (inferExpr prog env) p (.binary op (.place p) e) then (s, env) else
      if env.namesMember prog p then (.assign p (inferExpr prog env .unknown e).1, env) else
      let ⟨p', t, _⟩ := inferPlace prog env p
      if env.unchangeable prog p' then (.assign p' (inferExpr prog env .unknown e).1, env) else
      let e := env.updateOperand prog op t e fun _ => inferExpr prog env .unknown e
      let value (u : Ty) := let r := inferExpr prog env u e; (t.bind (lengthAs? prog · r)).getD r
      let vectors := if (lanesOf (.place p', t)).isNone then none else
        let (a, b) := if op == .pow then ((.place p', t), powerInPlace prog env e)
          else balanced op (.place p', t) (env.rightOperand prog op t e value)
        vectorOperator op a b
      if let some r := vectors then (.assign p' r.1, env) else
      if t == some .string && op == .add then
        let (rhs, u) := inferExpr prog env .string e
        (.expr (receiverCall t "+=" (stringReceiver p') [rhs] (ts := [u])).1, env)
      else if op == .mul && textTy t then
        let callee := textMulInPlace (t matches some (.str _))
        (.expr (.call callee [.place p', (inferExpr prog env .unknown e).1]), env)
      else
      if let some r := env.listOperation prog true op (.place p', t) (value (if takesOperandType e then t.getD .unknown else .unknown)) then
        (.expr r.1, env)
      else
      match t with
      | some (.struct s) =>
        (.expr (inPlaceCall prog env s op (.place p') e), env)
      | _ =>
        if op == .pow && t.any (·.isNum) then
          (.assign p' (.binary op (.place p') (powerInPlace prog env e).1), env) else
        let r := if t.any (·.isNum) && e matches .list .. then value (t.getD .unknown) else operandBeside prog op false t e value
        let (_, rhs) := balanced op (.place p', t) r
        -- `**=` has one method, unlike `**`, so an exponent that is no number misfits it.
        if op == .pow && t.any (·.isNum) && rhs.2.any (fun u => u != .unknown && !u.isNum) then
          (.expr (.call chainMisfit []), env)
        else (.assign p' (.binary op (.place p') rhs.1), env)
    | none => (.expr (inferExpr prog env .unknown (.call f [.place p, e])).1, env)
  | .expr e =>
    let (e', t) := env.unkeptValue prog (inferExpr prog env .unknown e)
    let view := t.any isView
    match e' with
    | .method _ m _ => if view || m == arrayGetName || env.keepsNoValue prog e' then (.discard e', env) else (.expr e', env)
    | .call .. => (if view || env.keepsNoValue prog e' then .discard e' else .expr (writtenSetter prog env (unkeptPieces e')), env)
    | _ => (.expr (writtenSetter prog env (unkeptPieces e')), env)
  | .discard (.call "print" args) =>
    match inferPrint prog env args with
    | .expr e => (.discard e, env)
    | s => (s, env)
  | .discard e =>
    let (a, t) := env.unkeptValue prog (inferExpr prog env .unknown e)
    (.discard (if t.any borrowedIterator then iteratorOrigin true a else borrowedTransfer (unkeptPieces a)), env)
  | .print args => (inferPrint prog env args, env)
  | .ret value =>
    (.ret (value.map fun e =>
      if result == .unknown then
        -- A returned view is a copy, whatever holds it (#1225).
        match inferTarget prog env result e with
        | (.place p, some (.listIter _ (.view _))) => .method p "copy" []
        | r => r.1
      else (inferExpr prog env result e).1), env)
  | s => (s, env)

end MojoGrimoire.Parse
