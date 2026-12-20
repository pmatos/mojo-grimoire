import MojoGrimoire.Parse.PreludeFields
import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Parse.WriteTargets
import MojoGrimoire.Parse.Overloads
import MojoGrimoire.Parse.Shadows
import MojoGrimoire.Parse.TraitDefaults

/-!
Type inference for what the parser leaves open: the type of a variable
declared as `var x = e`, and the type of a literal `[e₁, …, eₙ]`. This
module infers statements, functions and the program; inference inside an
expression, and what it expects there, is `MojoGrimoire.Parse.InferExpr`.

A variable takes the type of its initial value, `None` for a call that
returns nothing (#131), unless it declares one. A literal there is
expected to have the declared type of its variable, the type of the
place it is assigned to, or the function's result when it is returned.
A `ref` binding, and a function that returns a reference, keep a place as
it is (`inferTarget`), so a subscript of a user struct there is not read
through its getter (#198). A range subscript produces a value even here
(#239). Binding `ref r = p^` borrows the transfer:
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
(`inferCond`, #187). Each declaration of a set of overloads that the
model supports stands under a name of its own before inference starts
(`renameOverloads`, #417). A function that returns a reference borrows a
returned `p^`, which is the place `p^` too: the reference names `p`, which
is checked as for `return p`, and is not moved (`borrowReturned`, #1025).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Infers inside the expression `e`, expected to have the type `exp`, that
a `ref` binds or a function that returns a reference returns. A subscript
of a user struct stays a place. A range subscript gives a fresh value. -/
def inferTarget (prog : Program) (env : TyEnv) (exp : Ty) (e : Expr) : Expr × Option Ty :=
  match e with
  | .place (.var x) => nameValue prog env x
  | .place p => let q := inferPlace prog env p; (q.read, q.ty)
  | e => inferExpr prog env exp e

/-- Infers inside the condition `c` of an `if` or a loop, which tests a
struct that declares `__bool__` with it, or an `Int` or a list, and
borrows a transfer of an `Int` or a list (`toBool`, #187, #361). A struct
condition is the call that the compiler makes, so a `deinit self` takes
a copy or a transfer as any call does. A type without `__bool__` gets
the same `truth` test too. Its missing method is reported after typing
the operand and before reading it (`unaryMisfit`, #195). -/
def inferCond (prog : Program) (env : TyEnv) (c : Expr) : Expr :=
  let (c', t) := inferExpr prog env .unknown c
  if (lacks prog "__bool__" t).isSome then .unary .truth c'
  else toBool prog c' t

/-- The value `e` of `q[i] = e`, which the compiler reads before it calls
the getters of the subscripts read late in `i` (#191): such a subscript is
a call of its getter as a method, made as `e` is evaluated. -/
def eagerValue (prog : Program) : Expr → Expr
  | .call g (.place r :: args) =>
    if lateGetter prog g then .method r "__getitem__" args else .call g (.place r :: args)
  | e => e

mutual
/-- The literal `e` that initializes a value of a known type where it
stands, in a declaration, an assignment, a `return` or a discard
`_: t = e`; `source` is the literal as written. The compiler reads each element in its turn there, a
subscript read late too (#1421), as `eagerValue` does. An element written
`[x]`, which inference replaced by its `Int` element `x`, is a literal
again, built in its turn (#1397). -/
def eagerElems (prog : Program) (source : Expr) : Expr → Expr
  | .list t es => .list t (eagerList prog (match source with | .list _ ss => ss | _ => []) es)
  | e => e

/-- Each element of `es` as `eagerElems` says, written as in `sources`. -/
def eagerList (prog : Program) (sources : List Expr) : List Expr → List Expr
  | [] => []
  | .list t xs :: es =>
    eagerElems prog (sources.headD (.list t xs)) (.list t xs) :: eagerList prog sources.tail es
  | e :: es =>
    let v := eagerValue prog e
    (if sources.head? matches some (.list .unknown [_]) then .list .int [v] else v) ::
      eagerList prog sources.tail es
end

/-- The value `e`, written `source`, that initializes a value of the type
`t` where it stands: its literals are read as `eagerElems` says when `t`
takes a literal. -/
def standing (prog : Program) (t : Ty) (source e : Expr) : Expr :=
  match t with
  | .list _ | .array .. | .int => eagerElems prog source e
  | _ => e

/-- The value `e`, written `source`, that an element of an `Int` takes. A
literal `[x]` of type `Int` stays one: it is an operation, which is done
with what it reads before the setter reads the index (#1538). -/
def keptLiteral (source e : Expr) : Expr :=
  match source, e with
  | .list .unknown [_], .list .. => e
  | .list .unknown [_], e => .list .int [e]
  | _, e => e

/-- The call `S.__setitem__(q, i, v)` that a program writes, as the method
call `q.__setitem__(i, v)`: only `q[i] = v` types `v` against what the
getter gives, and that assignment is the call of the setter by name. -/
def writtenSetter (prog : Program) (env : TyEnv) : Expr → Expr
  | .call f (.place q :: args) =>
    match calleeMethod f with
    | some (s, "__setitem__", false) =>
      if (inferPlace prog env q).ty == some (.struct s) then .method q "__setitem__" args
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
      .print (if (env.lookup "print").isSome then typed.map (·.1) else typed.map (fun arg => borrowedTransfer (env.printArg prog arg)))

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
    let t := env.collectionType prog false t
    let init' := init.map fun raw => (raw, inferExpr prog env t raw)
    let t' := if t == .unknown then
        ((init'.bind fun (_, e, u) => materialized e u).getD .unknown) else t
    match init' with
    | some (raw, e, _) =>
      if borrowedIterator t' then
        (.refDecl x (iteratorOrigin false e), { env.push x t' with fixed := x :: env.fixed })
      else (.decl x t' (some (standing prog t raw e)), env.push x t')
    | none => (.decl x t' none, env.push x t')
  | .refDecl x e =>
    let (e', t) := inferTarget prog env .unknown e
    -- A literal binds a String temporary, and its explicit copy a
    -- literal one, as a variable does (`materialized`, #238).
    let literal := t matches some (.str _)
    let t := materialized e' t
    let e' := borrowedTransfer e'
    -- A search result, a copied range, iter(r) and either way of
    -- taking an element have fresh mutable storage. Binding the result
    -- of r.__iter__() directly still fails. A copy of a field or an
    -- element is an ordinary Int copy (#124).
    let fresh := if literal || env.stringTemporary prog e' t then t else match e' with
      | .call f [_] =>
        if (env.lookup f).isNone && builtinIteration prog f then t else none
      | .method p "__next__" [] =>
        if ((env.placeTy prog p).bind rangeType?).isSome then t else none
      | .method p m _ =>
        if searchResult (env.placeTy prog p) m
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
    (.refDecl x e', { binding.push x (t.getD .unknown) with fixed })
  | .assign (.index q i) e =>
    let ⟨q', qt, _⟩ := inferPlace prog env q
    match declaredMethod prog qt "__getitem__", declaredMethod prog qt "__setitem__" with
    | some (_, gd), some (s, fd) =>
      let args := match inferArgs prog env fd.params.tail [i, e] with
        | [i', e'] => [indexArg (otherParam gd) i i', eagerValue prog (standing prog (fd.params.getLast?.elim .unknown (·.ty)) e e')]
        | args => args
      (.expr (.call (methodCallee s "__setitem__") (.place q' :: args)), env)
    | _, _ =>
      let ⟨p', t, _⟩ := env.rangeRead prog q' qt fun exp => (inferExpr prog env exp i).1
      let value := standing prog (t.getD .unknown) e (inferExpr prog env (t.getD .unknown) e).1
      (.assign p' (if qt == some .int then keptLiteral e value else value), env)
  | .assign p e =>
    let ⟨p', t, _⟩ := inferPlace prog env p
    let (a, rhs) := inferExpr prog env (t.getD .unknown) e
    let value := if t.any borrowedIterator && rhs == t then iteratorOrigin false a
      else standing prog (t.getD .unknown) e a
    (.assign p' value, env)
  | .expr (.call f [.place p, e]) =>
    match augOps.find? (·.1 == f) with
    | some (_, op) =>
      let ⟨p', t, _⟩ := inferPlace prog env p
      if t == some .string && op == .add then
        let rhs := (inferExpr prog env .string e).1
        (.expr (stringCall "+=" (stringReceiver p') [rhs]).1, env)
      else if op == .mul && textTy t then
        let callee := textMulInPlace (t matches some (.str _))
        (.expr (.call callee [.place p', (inferExpr prog env .unknown e).1]), env)
      else
      match t with
      | some (.struct s) =>
        let m := inPlaceMethod op
        let prms := ((declaredMethod prog t m).map (·.2.params.tail)).getD []
        (.expr (.call (methodCallee s m) (.place p' :: inferArgs prog env prms [e])), env)
      | _ =>
        let u := if t == some .int && e matches .list .. then .int else .unknown
        (.assign p' (.binary op (.place p') (inferExpr prog env u e).1), env)
    | none => (.expr (inferExpr prog env .unknown (.call f [.place p, e])).1, env)
  | .expr e =>
    let (e', _) := inferExpr prog env .unknown e
    match e' with
    | .method _ m _ => if m == arrayGetName then (.discard e', env) else (.expr e', env)
    | _ => (.expr (writtenSetter prog env e'), env)
  | .discard (.call "print" args) =>
    match inferPrint prog env args with
    | .expr e => (.discard e, env)
    | s => (s, env)
  | .discard e =>
    let (a, t) := inferExpr prog env .unknown e
    (.discard (if t.any borrowedIterator then iteratorOrigin true a else borrowedTransfer a), env)
  | .print args => (inferPrint prog env args, env)
  | .ret value =>
    (.ret (value.map fun e => (if result == .unknown then inferTarget prog env result e
      else inferExpr prog env result e).1), env)
  | s => (s, env)

/-- Resolve a destination in its own scope, then expand a write into a
read, late through a setter (`lateStore`), and a write. Each saved index
sees the preceding bindings. -/
def bindTargets (prog : Program) (result : Ty) (env : TyEnv) (s : Stmt) : Option (List Stmt × TyEnv) := do
  let (bindings, store, late) ← bindTarget prog env s
  let (rev, final) := (bindings ++ [store]).foldl (init := ([], env)) fun (ss, scope) st =>
    let (st', scope') := inferSimpleStmt prog result scope st
    (st' :: ss, scope')
  return ((rev.modifyHead late).reverse, final)

mutual
/-- Infer the statement and any nested blocks in the enclosing scope. -/
def inferStmt (prog : Program) (result : Ty) (out : Option Name) (env : TyEnv) :
    Stmt → Stmt × TyEnv
  | .ifElse c a b =>
    (.ifElse (inferCond prog env c) (inferBlock prog result out env a)
      (inferBlock prog result out env b), env)
  | .whileLoop c body =>
    (.whileLoop (inferCond prog env c) (inferBlock prog result out env body), env)
  | s => inferSimpleStmt prog result env s

/-- Infers inside the statements of a block, in order. In a function whose
`out` parameter `out` is the result, `return e` initializes it with `e`,
which the model reads as the assignment to it and then a bare `return`; a
`return` of its bare source name is left for validation to reject,
even if a declaration in that block shadows it. A `for` snapshots its
bounds in a fresh cursor before the first test. Every iteration advances
the cursor before the user body, so a `continue` reaches the next value.
Each cursor increases the number of names in scope, keeping nested and
successive loops distinct (#1029). -/
def inferBlock (prog : Program) (result : Ty) (out : Option Name) (env : TyEnv) :
    List Stmt → List Stmt
  | [] => []
  | .whileLoop (.call forHeader [source]) (.decl x _ none :: body) :: rest =>
    let (source, t) := inferExpr prog env .unknown source
    let loop := env.forLoop x source (t.getD .unknown) (env.refResult prog source)
    loop.setup ++ (.whileLoop loop.more
      (loop.next :: inferBlock prog result out loop.inner body) ::
      inferBlock prog result out loop.outer rest)
  | .ret (some e) :: rest =>
    match out with
    | some r =>
      let e' := standing prog result e (inferExpr prog env result e).1
      let namesOut := match e with
        | .place (.var x) => bindsSourceName r x
        | _ => false
      if namesOut then .ret (some e') :: inferBlock prog result out env rest
      else .assign (.var r) e' :: .ret none :: inferBlock prog result out env rest
    | none => .ret (some (standing prog result e (inferExpr prog env result e).1)) ::
        inferBlock prog result out env rest
  | s :: rest =>
    match bindTargets prog result env s with
    | some (here, env') => here ++ inferBlock prog result out env' rest
    | none =>
      let (s', env') := inferStmt prog result out env s
      s' :: inferBlock prog result out env' rest
end

mutual
/-- The statement `s` of a function that returns a reference, but with each
`p^` it returns, also inside `s`, as the place `p^`, which the compiler
borrows (`borrowedTransfer`, #1025). -/
def borrowReturned : Stmt → Stmt
  | .ret value => .ret (value.map borrowedTransfer)
  | .ifElse c a b => .ifElse c (borrowReturnedIn a) (borrowReturnedIn b)
  | .whileLoop c body => .whileLoop c (borrowReturnedIn body)
  | s => s

/-- The statements of a block, each as `borrowReturned` gives it. -/
def borrowReturnedIn : List Stmt → List Stmt
  | [] => []
  | s :: rest => borrowReturned s :: borrowReturnedIn rest
end

/-- What inference starts the body of the function `fd` from: the type it
expects of a returned value, the `out` parameter that is the result, if
any, and the types of the parameters, of which those taken `read` or
`ref` may not change, with the structs that the declarations resolve in
their order, `resolved` (`TyEnv.resolved`). A function that returns a
reference expects its result type of the value it returns: Mojo checks a
literal against that type before checking its memory origin (#1016). -/
def FunDecl.inferStart (resolved : List Name) (fd : FunDecl) : Ty × Option Name × TyEnv :=
  let result := fd.resultOut.map (·.ty) |>.getD fd.result
  let fixed := fd.params.filter fun p => p.conv == .read || p.conv == .ref
  (result, fd.resultOut.map (·.name),
    { vars := fd.params.map fun p => (p.name, p.ty), fixed := fixed.map (·.name), resolved })

/-- Infers inside a function, from its parameters (`FunDecl.inferStart`).
A function that returns a reference borrows the `p^` it returns
(`borrowReturned`), found once inference has made the `^` of a value
passed by register the place itself. -/
def inferFun (prog : Program) (resolved : List Name) (fd : FunDecl) : FunDecl :=
  let fd := FunDecl.collectionTypes prog fd
  let (result, out, env) := FunDecl.inferStart resolved fd
  let body := inferBlock prog result out env fd.body
  { fd with body := if fd.origin.isSome then borrowReturnedIn body else body }

/-- Infers inside a struct's initializer, destructor and methods. -/
def inferStruct (prog : Program) (resolved : List Name) (sd : StructDecl) : StructDecl :=
  { sd with
    init := sd.init.map (inferFun prog resolved)
    deinit := sd.deinit.map (fun b => inferBlock prog .noneType none { vars := [("self", .struct sd.name)], resolved } b)
    methods := sd.methods.map (inferFun prog resolved) }

/-- Infers inside every declaration of a program, whose supported overload
sets it first puts under their internal names (`renameOverloads`), then
supplying the methods of traits (`supplyTraitMethods`) and each
comparison default (`supplyComparisons`), so that
each declaration of one name stands alone and each call of an overloaded
name names the declaration it runs. The structs that the declarations
resolve in their order are found once for the program (#880). -/
def inferProgram (prog : Program) : Program :=
  let renamed := supplyComparisons (supplyTraitMethods (renameOverloads prog))
  let resolved := resolvedInOrder renamed
  { renamed with
    structs := renamed.structs.map (inferStruct renamed resolved),
    funs := renamed.funs.map (inferFun renamed resolved) }

/-- The program of the core calculus that the program `raw`, as parsed,
stands for: the types that a variable hides are marked (`markHidden`) and
the fields of the type `List` (`markPreludeFields`), then
`Self` is resolved, then each declaration that shadows a variable of an
enclosing block takes a name of its own (`unshadow`, #1017), then
inference fills in what the program leaves open. The parser has already
bound the builtin type names that the program's structs take
(`MojoGrimoire.Parse.parseLines`). -/
def inferRaw (raw : Program) : Program :=
  inferProgram (unshadow (resolveSelf (markPreludeFields (markHidden raw))))

/-- Parses the text of a `.mojo` file into a program of the core calculus,
as `inferRaw` gives it. It does not check the constructs outside the
subset, which `MojoGrimoire.Parse.parseSubset` does. -/
def parse (source : String) : Except SyntaxError Program := do
  pure (inferRaw (← parseRaw source))

end MojoGrimoire.Parse
