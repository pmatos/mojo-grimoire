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
- With one that takes the error too (`errorExit?`), an error of the body goes
  to a handler of its own instead, as that of an `except` for the type that this
  `__exit__` takes (`handledTry`), which calls it and raises the error again unless
  the result is true. The errors of the plain `M.__exit__()` do not go
  there, so the body is that of a `$leaving`: a cleanup of every way out but
  that of an error, inside the `try`.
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
  | some (.struct s) => (findStruct prog s).elim [] fun sd => sd.methods.filter (baseName ·.name == name)
  | _ => []

/-- The call of the method `name` of the manager at the place `m`, one of the
declarations `ds`. A manager that the hidden variable owns is moved into a
method that consumes it. -/
def TyEnv.managerCall (env : TyEnv) (m : Place) (name : Name) (ds : List FunDecl) (args : List Expr) : Expr :=
  let consumed := env.holdsManager m && !ds.isEmpty && ds.all consumesSelf
  .method (if consumed then .transferred m else m) name args

/-- Whether the method `fd` can be called with one positional argument of a
type that is not known yet: not one that changes it. Each other parameter
must have a default. -/
def takesError (prog : Program) (s : Name) (fd : FunDecl) : Bool :=
  let key := s ++ "." ++ fd.name
  let defaults := (prog.defaults.lookup key).getD []
  match fd.params.tail with
  | e :: rest => fd.params.head?.any (·.name == "self") && e.conv != .mutable && e.conv != .out &&
      ((prog.markers.lookup key).getD {}).star != some 1 && rest.all fun p => (defaults.lookup p.name).isSome
  | [] => false

/-- The `__exit__` that takes the error of the body of a `with`, among the
declarations `ds` of the struct `s`: the one that can be called with an
argument of a type that is not known yet (`takesError`). Two such cancel each
other. -/
def errorExit? (prog : Program) (s : Name) (ds : List FunDecl) : Option FunDecl :=
  match ds.filter (takesError prog s) with
  | [fd] => some fd
  | _ => none

/-- Whether a `with` never calls the method `m` with the parameters in brackets
`sig`, where the struct `s` also declares `others` without any: an `__exit__` that
asks its error for more than any value may have, or beside another that takes an
error (#1821). -/
def neverExit (p : Program) (s m : Name) (others : List FunDecl) (sig : CtSig) : Bool :=
  m == "__exit__" && (others.any (fun fd => fd.name == m && takesError p s fd) || sig.params.any fun q => q.bounds.any
    (!["AnyType", "Movable", "Copyable", "ImplicitlyCopyable", "Deinitable"].contains ·))

/-- The `__exit__` for errors of the manager at the place `m`, if its type has
one. -/
def TyEnv.errorExitAt? (prog : Program) (env : TyEnv) (m : Place) : Option FunDecl :=
  errorExit? prog ((env.placeTy prog m).elim "" structOf) (env.managerMethods prog m "__exit__")

/-- The scope of the body of a `with` in the scope `env` of its manager. An error
that goes to an `__exit__` for errors is made in the type that this one takes, as
one that leaves a function is in the type that the function raises. -/
def TyEnv.enteringBody (env : TyEnv) : TyEnv :=
  match env.errors.exits with
  | some t => { env with errors := { env.errors with goal := some t, guarded := false, exits := none } }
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

/-- Whether the `__enter__` of the manager at the place `m` returns a value of
a type that is passed in registers. Such a value is ready before the place
that takes it is found, whose subscripts are evaluated then. A value of any
other type is built in its place, as by an assignment. -/
def TyEnv.entersInRegisters (prog : Program) (env : TyEnv) (m : Place) : Bool :=
  (env.managerMethods prog m "__enter__").all fun fd =>
    byValueIn prog fd.result || match fd.result with
      | .struct s => (findStruct prog s).any passedInRegisters
      | _ => false

/-- The statement `s` of a `with`, with the call of `__enter__` that it holds
found, and the manager or what `__enter__` returns bound to a reference when
no variable is to own it: a manager that is a place or that a returned
reference names, and a returned reference that the program gives no name. -/
def TyEnv.entering (prog : Program) (env : TyEnv) (s : Stmt) : Stmt :=
  let entered (bind : Expr → Stmt) : Expr → Stmt
    | .call "$enter" [.place m] => match env.notEntered? prog m with
      | some err => failing err
      | none => bind (env.managerCall m "__enter__" (env.managerMethods prog m "__enter__") [])
    | e => bind e
  match s with
  | .assign p (.call "$stored" [.call "$enter" [.place m], .place stored]) =>
    if env.entersInRegisters prog m || (env.notEntered? prog m).isSome then .assign p (.transfer stored)
    else entered (.assign p) (enterCall m)
  | .decl x t (some e) =>
    if x.startsWith storedName && !(match e with
        | .call _ [.place m] => env.entersInRegisters prog m || (env.notEntered? prog m).isSome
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

/-- What the handler of the errors of the body of a `with` does, given the
error in the variable that `env` says (`ErrorScope.caught`) and the `__exit__`
for errors `fd`: it stops the error when the result is true, and raises it again
otherwise. -/
def BodyScope.errorHandler (sc : BodyScope) (env : TyEnv) (m : Place) (fd : FunDecl) : List Stmt :=
  let (first, env, c) := sc.lowerHead env (bindExpr sc.prog env (env.managerCall m fd.name [fd] [.place (.var leavingErrorName)]))
  let again := (raiseStmts sc.prog env []).foldl (init := ([], env)) fun (here, env) s =>
    let (more, env) := sc.implied env s
    (here ++ more, env)
  first ++ [.ifElse (inferCond sc.prog env c) [] (again.1 ++ if env.errors.allowed then misraised sc.prog env again.1 else [])]

/-- The type of the error that the `__exit__` for errors `fd` takes. -/
def exitErrorTy (fd : FunDecl) : Ty := (fd.params[1]?.map (·.ty)).getD .unknown

/-- Why the `__exit__` for errors `fd` is rejected even when the body of the
`with` cannot raise, if it is, in a function that may raise or in a `try`:
its result must be a condition, and the type of the error that it takes one that
the function can raise again. -/
def TyEnv.wrongExit? (prog : Program) (env : TyEnv) (fd : FunDecl) : Option CheckError := do
  guard env.errors.allowed
  if let some err := lacks prog "__bool__" (some fd.result) then return err
  let goal ← env.errors.goal
  guard (!env.errors.guarded && !errorFits prog (exitErrorTy fd) goal)
  return .typeMismatch goal (exitErrorTy fd)

/-- The body `body` of a `with` whose manager is at the place `m` in the scope
`env`, and whose target is at the place `v` in the scope `inner`, if any, with
what runs when the body is left. -/
def BodyScope.leaving (sc : BodyScope) (env inner : TyEnv) (m : Place) (v : Option Place) (body : List Stmt) :
    List Stmt :=
  let exits := env.managerMethods sc.prog m "__exit__"
  if exits.isEmpty then [finallyTry sc.prog inner body (v.toList.map fun v => .discard (.place v))] else
  let plain := (sc.implied env (.expr (env.managerCall m "__exit__" exits []))).1
  match env.errorExitAt? sc.prog m with
  | none => [finallyTry sc.prog inner body plain]
  | some fd =>
    match env.wrongExit? sc.prog fd with
    | some err => [.ifElse (.call "$finally" []) body [failing err]]
    | none =>
      let x := leavingErrorName
      let handler (e : TyEnv) := sc.errorHandler
        { env.push x ((e.lookup x).getD .unknown) with errors := e.errors } m fd
      match handledTry sc.prog inner body none [⟨some (exitErrorTy fd), some x, handler⟩] with
      | .ifElse c first b :: rest => .ifElse c [.ifElse (.call "$leaving" []) first plain] b :: rest
      | ss => ss

/-- The statements of the scope in which the manager at the place `m` has
been entered, with its body, the last one, as `BodyScope.leaving` gives it. The
variables of `inner` are those of `env` and those that the statements before
declare. -/
def BodyScope.within (sc : BodyScope) (env inner : TyEnv) (m : Place) : List Stmt → List Stmt
  | [.ifElse (.call "$body" [.place v]) body _] => sc.leaving env inner m v body
  | [.ifElse (.call "$body" _) body _] => sc.leaving env inner m none body
  | s :: rest => s :: sc.within env (declaredBy s) m rest
  | [] => []
where
  /-- The scope after the statement `s`. -/
  declaredBy : Stmt → TyEnv
    | .decl x t _ => inner.push x t
    | s@(.refDecl ..) => (inferSimpleStmt sc.prog .unknown inner s).2
    | _ => inner

end MojoGrimoire.Parse
