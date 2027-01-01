import MojoGrimoire.Parse.ConditionalStmts
import MojoGrimoire.Parse.BindCalls
import MojoGrimoire.Parse.WithForm
import MojoGrimoire.Parse.Handlers

/-!
What a `with` does (#1821), found once the type of its manager is known.

The parser reads `with M as x: body` as a scope that holds the manager and
the statements that bind `x` to `M.__enter__()` (`MojoGrimoire.Parse.WithForm`).
A manager that is not a place is kept in a hidden variable, and one that is
stays where it is, so a subscript or a call that returns a reference is
bound to a reference (`TyEnv.entering`). A method that consumes `self` takes
the hidden variable whole, and a place as any call does.

What runs when the body is left depends on whether the type of the manager
has an `__exit__` (`BodyScope.leaving`):

- With one, the body is the protected body of a `finally` whose cleanup
  calls `M.__exit__()`, so the manager lives until then, on every way out.
- Without one, the cleanup of that `finally` reads what `__enter__`
  returned, which therefore lives until the body is left, and the manager
  dies right after `__enter__`.
- With one that takes the error too (`errorExit?`, or `openExit?` for one with
  parameters in brackets), an error of the body goes
  to a handler of its own instead, as that of an `except` for the type that this
  `__exit__` takes (`handledTry`), which calls it and raises the error again unless
  the result is true. The errors of the plain `M.__exit__()` do not go
  there, so the body is that of a `$leaving`: a cleanup of every way out but
  that of an error, inside the `try`.

Without such a one, the errors of the body leave it as errors of one type
(`BodyScope.asOneError`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the place `m` of a manager is a hidden variable that owns it. -/
def TyEnv.holdsManager (env : TyEnv) (m : Place) : Bool :=
  match m with
  | .var x => x.startsWith managerName && !env.localRefs.contains x
  | _ => false

/-- The name of the struct that the type `t` is. -/
def structOf : Ty → Name
  | .struct s => heldStruct s
  | _ => ""

/-- Whether the method `fd` consumes its receiver. -/
def consumesSelf (fd : FunDecl) : Bool :=
  fd.params.head?.any fun p => p.name == "self" && (p.conv == .owned || p.conv == .deinit)

/-- The declarations of the method `name` of the manager at the place `m`. -/
def TyEnv.managerMethods (prog : Program) (env : TyEnv) (m : Place) (name : Name) : List FunDecl :=
  match env.placeTy prog m with
  | some (.struct s) => (findStruct prog s).elim [] fun sd =>
      -- Nothing leaves a `with` when only an extension gives an `__exit__` (#2503).
      if name == "__exit__" && !(prog.ownMethods sd).any (baseName ·.name == name) then [] else
      sd.methods.filter (baseName ·.name == name)
  | _ => []

/-- The call of the method `name` of the manager at the place `m`, one of the
declarations `ds`. A manager that the hidden variable owns is moved into a
method that consumes it. -/
def TyEnv.managerCall (env : TyEnv) (m : Place) (name : Name) (ds : List FunDecl) (args : List Expr) : Expr :=
  let consumed := env.holdsManager m && !ds.isEmpty && ds.all consumesSelf
  .method (if consumed then .transferred m else m) name args

/-- The parameters of the method `fd` after its receiver: all of them when it is
static. -/
def paramsAfterSelf (fd : FunDecl) : List Param :=
  if fd.params.head?.any (·.name == "self") then fd.params.drop 1 else fd.params

/-- Whether the method `fd`, whose defaults and markers have the key `key`, can be
called with one positional argument of a type that is not known yet: not one that
changes it. Each other parameter must have a default, but for the last `more` ones,
which every call gives (`toldArgs`). -/
def takesError (prog : Program) (key : Name) (fd : FunDecl) (more : Nat := 0) : Bool :=
  let defaults := (prog.defaults.lookup key).getD []
  let own := paramsAfterSelf fd
  match own.take (own.length - more) with
  | e :: rest => e.conv != .mutable && e.conv != .out &&
      ((prog.markers.lookup key).getD {}).star != some (fd.params.length - own.length) &&
      rest.all fun p => (defaults.lookup p.name).isSome
  | [] => false

/-- The `__exit__` that takes the error of the body of a `with`, among the
declarations `ds` of the struct `s`: the one that can be called with an
argument of a type that is not known yet, beside the last `more` ones
(`takesError`). Two such cancel each
other, but for a static one beside one with a receiver. -/
def errorExit? (prog : Program) (s : Name) (ds : List FunDecl) (more : Nat) : Option FunDecl :=
  let fit := ds.filter fun fd => takesError prog (s ++ "." ++ fd.name) fd more
  match fit.filter (·.params.head?.any (·.name == "self")), fit with
  | [fd], _ | [], [fd] => some fd
  | _, _ => none

/-- The index of the method of the struct `sd`, as the program `p` writes it, that a
`with` calls for an error when that is one with parameters in brackets: the only
`__exit__` with such parameters that takes the error, whose type is one of them
that asks for no more than any value may have, or names none of them. One
without such parameters comes first (`errorExit?`). -/
def openExit? (p : Program) (sd : StructDecl) (signatureOf : Nat → Option CtSig) : Option Nat := do
  let exits := (sd.methods.zipIdx.filter (·.1.name == "__exit__")).zipIdx.filter fun ((fd, _), n) =>
    takesError p (sd.name ++ "." ++ overloadName fd.name n) fd
  let anyValue := ["AnyType", "Movable", "Copyable", "ImplicitlyCopyable", "Deinitable"]
  let fits (sig : CtSig) (t : Ty) : Bool := match sig.params.find? (Ty.struct ·.name == t) with
    | some q => q.bounds.all anyValue.contains
    | none => (Ty.structNames t).all fun x => !sig.params.any (·.name == x)
  guard (exits.all fun ((_, k), _) => (signatureOf k).isSome)
  match exits.filter fun ((fd, k), _) => (signatureOf k).any (fits · (((paramsAfterSelf fd).head?.map (·.ty)).getD .unknown)) with
  | [((_, k), _)] => some k
  | _ => none

/-- The `__exit__` for errors of the manager at the place `m`, if its type has
one: the one that `told` says (`toldExit?`), if it does. -/
def TyEnv.errorExitAt? (prog : Program) (env : TyEnv) (m : Place) (told : List Expr) : Option FunDecl :=
  let s := (env.placeTy prog m).elim "" structOf
  match toldExit? told with
  | some (some (.method _ f _)) => (findStruct prog s).bind (·.methods.find? (·.name == f))
  | some _ => none
  | none => errorExit? prog s (env.managerMethods prog m "__exit__") (toldArgs told).length

/-- The scope of the body of a `with` in the scope `env` of its manager. An error
that goes to an `__exit__` for errors is made in the type that this one takes, as
one that leaves a function is in the type that the function raises. Where no error
may leave the `with`, it stays as it is, and is rejected for that. -/
def TyEnv.enteringBody (env : TyEnv) : TyEnv :=
  match env.errors.exits with
  | some t => { env with errors := { env.errors with
      goal := (some t).filter fun _ => env.errors.allowed, guarded := false, exits := none } }
  | none => env

/-- Why the manager at the place `m` cannot be entered, if it cannot: it is the
name of a type, which nothing can hold, or its type has no `__enter__`, or only one that consumes it and an `__exit__` too, which
would then have nothing to leave. -/
def TyEnv.notEntered? (prog : Program) (env : TyEnv) (m : Place) : Option CheckError := do
  if let .var x := m then
    if (env.lookup x).isNone && (namesType prog x || namesGeneric prog x || namesPreludeTrait prog x) then
      return .typeAsValue x
  let t ← (env.placeTy prog m).filter (· != .unknown)
  let ds := env.managerMethods prog m "__enter__"
  if ds.isEmpty then return .missingMethod t "__enter__"
  guard (ds.all consumesSelf && !(env.managerMethods prog m "__exit__").isEmpty)
  return .consumingManager (structOf t)

/-- Whether a value of the type `t` is passed in registers: a number, a `Bool`, a
struct that says so, or a tuple or an optional value of such ones, `n` levels
deep. -/
def inRegisters (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => byValueIn prog t || match tupleTypes? prog t, heldTy? prog t, t with
    | some ts, _, _ => ts.all (inRegisters prog n)
    | _, some u, _ => inRegisters prog n u
    | _, _, .struct s => (findStruct prog s).any passedInRegisters
    | _, _, _ => false

/-- Whether the `__enter__` of the manager at the place `m` returns a value of
a type that is passed in registers. Such a value is ready before the place
that takes it is found, whose subscripts are evaluated then. A value of any
other type is built in its place, as by an assignment. -/
def TyEnv.entersInRegisters (prog : Program) (env : TyEnv) (m : Place) : Bool :=
  (env.managerMethods prog m "__enter__").all fun fd => inRegisters prog 32 fd.result

/-- The statement `s` of a `with`, with the call of `__enter__` that it holds
found, and the manager or what `__enter__` returns bound to a reference when
no variable is to own it: a manager that is a place or that a returned
reference names, and a returned reference that the program gives no name. -/
def TyEnv.entering (prog : Program) (env : TyEnv) (s : Stmt) : Stmt :=
  let entered (bind : Expr → Stmt) : Expr → Stmt
    | .call "$enter" (.place m :: args) => match env.notEntered? prog m with
      | some err => failing err
      | none => bind (env.managerCall m "__enter__" (env.managerMethods prog m "__enter__") args)
    -- The name of a type, which the pass of compile-time code has read.
    | e@(.call "$enter" [.call f []]) => (typeValue? f).elim (bind e) fun x => failing (.typeAsValue x)
    | e => bind e
  match s with
  | .assign p (.call "$stored" [.call "$enter" (.place m :: args), .place stored]) =>
    if env.entersInRegisters prog m || (env.notEntered? prog m).isSome then .assign p (.transfer stored)
    else entered (.assign p) (enterCall m args)
  | .decl x t (some e) =>
    if x.startsWith storedName && !(match e with
        | .call _ (.place m :: _) => env.entersInRegisters prog m || (env.notEntered? prog m).isSome
        | _ => true) then .pass else entered (fun e =>
    let place := x.startsWith managerName && match e with
      | .place (.index q i) =>
        (declaredMethod prog (env.placeTy prog q) (getterOf i)).isNone || getsReference prog env q i
      | .place _ => true
      | _ => false
    if place || (x.startsWith managerName || x.startsWith enteredName) && env.refResult prog e then .refDecl x e
    else .decl x t (some e)) e
  | .refDecl x e => entered (.refDecl x) e
  | .discard e => entered .discard e
  | s => s

/-- The statement `s`, which a `with` stands for in the scope `env`, as
inference gives it. -/
def BodyScope.implied (sc : BodyScope) (env : TyEnv) (s : Stmt) : List Stmt × TyEnv :=
  sc.inferSimple env (bindCalls sc.prog env s) []

/-- The statements that raise the error of a handler in the scope `env` again. -/
def BodyScope.raisedAgain (sc : BodyScope) (env : TyEnv) : List Stmt :=
  let (again, env) := (raiseStmts sc.prog env []).foldl (init := ([], env)) fun (here, env) s =>
    let (more, env) := sc.implied env s
    (here ++ more, env)
  again ++ if env.errors.allowed then misraised sc.prog env again else []

/-- What the handler of the errors of the body of a `with` does, given the
error in the variable that `env` says (`ErrorScope.caught`) and the `__exit__`
for errors `fd`, which takes `args` too: it stops the error when the result is true,
and raises it again otherwise. -/
def BodyScope.errorHandler (sc : BodyScope) (env : TyEnv) (m : Place) (fd : FunDecl) (args : List Expr) : List Stmt :=
  let (first, env, c) := sc.lowerHead env (bindExpr sc.prog env (env.managerCall m fd.name [fd] (.place (.var leavingErrorName) :: args)))
  first ++ [.ifElse (inferCond sc.prog env c) [] (sc.raisedAgain env)]

/-- The body `body` of a `with` that no `__exit__` for errors leaves, in the scope
`env`: its errors go on as errors of one type, that of a handler for all of them
(`restError`). -/
def BodyScope.asOneError (sc : BodyScope) (env : TyEnv) (body : List Stmt) : List Stmt :=
  if env.errors.allowed && (distinctTypes (blockErrors sc.prog env body)).length > 1 then
    handledTry sc.prog env body none
      [⟨none, some (hiddenError env ++ "$one"), fun e => sc.raisedAgain { env.push (hiddenError env ++ "$one") ((e.lookup (hiddenError env ++ "$one")).getD .unknown) with errors := e.errors }⟩]
  else body

/-- The type of the error that the `__exit__` for errors `fd` takes: that of its
second parameter, or of its result when it has none, as only a static one may. -/
def exitErrorTy (fd : FunDecl) : Ty := (fd.params[1]?.map (·.ty)).getD fd.result

/-- Why the `__exit__` for errors `fd` is rejected even when the body of the
`with` cannot raise, if it is, in a function that may raise or in a `try`:
its result must be a condition, and the type of the error that it raises itself and
of the one that it takes one that the function can raise. -/
def TyEnv.wrongExit? (prog : Program) (env : TyEnv) (fd : FunDecl) : Option CheckError := do
  guard env.errors.allowed
  if let some err := lacks prog "__bool__" (some fd.result) then return err
  let goal ← env.errors.goal
  guard !env.errors.guarded
  let wrong ← (errorsOf prog fd ++ [exitErrorTy fd]).find? (!errorFits prog · goal)
  return .typeMismatch goal wrong

/-- The body `body` of a `with` whose manager is at the place `m` in the scope
`env`, and whose target is at the place `v` in the scope `inner`, if any, with
what runs when the body is left. `told` says which `__exit__` takes an error, if
the pass of compile-time code found it (`toldExit?`). A static `__exit__` takes the
manager as an argument, so one for errors has no call that fits. -/
def BodyScope.leaving (sc : BodyScope) (env inner : TyEnv) (m : Place) (told : List Expr) (v : Option Place)
    (body : List Stmt) : List Stmt :=
  let exits := env.managerMethods sc.prog m "__exit__"
  let isStatic (fd : FunDecl) := !fd.params.head?.any (·.name == "self")
  let raised := distinctTypes (blockErrors sc.prog inner body)
  if exits.isEmpty && (toldExit? told).isNone then
    [finallyTry sc.prog inner (sc.asOneError inner body) (v.toList.map fun v => .discard (.place v))] else
  let plain := if exits.all isStatic then
      if exits.any (·.params.length == 1) && !env.errors.allowed then
        (sc.implied env (.expr (.method m "__exit__" [.place m]))).1
      else [failing (.arityMismatch "__exit__" 0 1)]
    else (sc.implied env (.expr (env.managerCall m "__exit__" (exits.filter (!isStatic ·)) (toldArgs told)))).1
  let x := leavingErrorName
  let handled (t : Ty) (handler : TyEnv → List Stmt) : List Stmt :=
    match handledTry sc.prog inner body none [⟨some t, some x, handler⟩] with
      | .ifElse c first b :: rest => .ifElse c [.ifElse (.call "$leaving" []) first plain] b :: rest
      | ss => ss
  match env.errorExitAt? sc.prog m told, (toldExit? told).join with
  | none, some e =>
    if env.errors.allowed then body ++ [.expr e] else [finallyTry sc.prog inner body plain]
  | none, none => [finallyTry sc.prog inner (sc.asOneError inner body) plain]
  | some fd, asked =>
    let apart := match restError sc.prog raised with
      | .error (t, u) => [.expr (.call noCommonCall [typeOperand t, typeOperand u])]
      | .ok _ => []
    if asked.isSome && env.errors.allowed && !apart.isEmpty then apart ++ body else
    if isStatic fd then
      if !env.errors.allowed then [finallyTry sc.prog inner body plain]
      else handled (exitErrorTy fd) (fun _ => []) ++ [failing (.noMatchingMethod "__exit__")]
    else if !env.errors.allowed && !raised.isEmpty then [finallyTry sc.prog inner body plain]
    else match env.wrongExit? sc.prog fd with
    | some err => [.ifElse (.call "$finally" []) body [failing err]]
    | none => handled (exitErrorTy fd) fun e =>
      sc.errorHandler { env.push x ((e.lookup x).getD .unknown) with errors := e.errors } m fd (toldArgs told)

/-- The statements of the scope in which the manager at the place `m` has
been entered, with its body, the last one, as `BodyScope.leaving` gives it. The
variables of `inner` are those of `env` and those that the statements before
declare. -/
def BodyScope.within (sc : BodyScope) (env inner : TyEnv) (m : Place) (told : List Expr) : List Stmt → List Stmt
  | [.ifElse (.call "$body" [.place v]) body _] => sc.leaving env inner m told v body
  | [.ifElse (.call "$body" _) body _] => sc.leaving env inner m told none body
  | s :: rest => s :: sc.within env (declaredBy s) m told rest
  | [] => []
where
  /-- The scope after the statement `s`. -/
  declaredBy : Stmt → TyEnv
    | .decl x t _ => inner.push x t
    | s@(.refDecl ..) => (inferSimpleStmt sc.prog .unknown inner s).2
    | _ => inner

end MojoGrimoire.Parse
