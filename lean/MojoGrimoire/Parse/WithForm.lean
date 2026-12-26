import MojoGrimoire.Parse.Unpacking

/-!
How a program writes a `with` (#1821).

`with M as x: body` is read as the statement `withForm`: a scope that holds
the manager `M`, and in it a second one, which names the manager and holds
the statements that bind `x` to what `__enter__` returns, `enterCall`, and
then the body, a scope of its own, since it may declare `x` again. A manager
that is a variable, or a field of one, is used where it is (`standsAt?`);
any other is held by the hidden variable `managerName`. When the target is
left out or is `_`, the hidden variable `enteredName` holds what `__enter__`
returns. Inference gives the parts their meaning, which depends on the
methods that the type of the manager has (`MojoGrimoire.Parse.With`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The hidden variable that holds the manager of a `with`. -/
def managerName : Name := "$manager"

/-- The hidden variable that holds what `__enter__` returns when the program
does not name it. -/
def enteredName : Name := "$entered"

/-- The hidden variable that holds what `__enter__` returns before the place
that the program names takes it. -/
def storedName : Name := "$stored"

/-- The hidden variable that holds the error that ends the body. -/
def leavingErrorName : Name := "$error"

/-- The hidden variable whose declaration is rejected when the methods of the
manager do not fit. -/
def failedName : Name := "$failed"

/-- The call of the `__enter__` of the manager at the place `m`. -/
def enterCall (m : Place) (args : List Expr := []) : Expr := .call "$enter" (.place m :: args)

/-- The head of the scope of a `with`. -/
def withHead : Expr := .call "$with" []

/-- The head of the scope in which the manager at the place `m` has been
entered. -/
def withinHead (m : Place) : Expr := .call "$within" [.place m]

/-- What stands after the manager in the head of its scope (`withinHead`) once
the pass of compile-time code has found the `__exit__` for errors: the call of
it, or nothing for a manager that has none. -/
def onErrorCall : Name := "$onError"

/-- The `__exit__` for errors that the operands `told`, which follow the manager in
the head of its scope, say, if they say one or that there is none
(`onErrorCall`). -/
def toldExit? (told : List Expr) : Option (Option Expr) :=
  told.findSome? fun | .call f es => if f == onErrorCall then some es.head? else none | _ => none

/-- What stands after the manager in the head of its scope (`withinHead`) when
its type holds closures: the variables that `__exit__` takes for them. -/
def onExitCall : Name := "$onExit"

/-- The arguments for the closures in the manager that the operands `told`, which
follow it in the head of its scope, say (`onExitCall`). -/
def toldArgs (told : List Expr) : List Expr :=
  (told.findSome? fun | .call f es => if f == onExitCall then some es else none | _ => none).getD []

/-- The head of the body of a `with` whose target is, or is in, the place
`v`, if any. -/
def bodyHead (v : Option Place) : Expr := .call "$body" (v.toList.map .place)

/-- The place that the expression `e` is, when a `with` uses it where it is
whatever its type: a variable, or a field of one. -/
def standsAt? : Expr → Option Place
  | .place p => if fields p then some p else none
  | _ => none
where
  /-- Whether the place is a variable or a field of one. -/
  fields : Place → Bool
    | .var _ => true
    | .field p _ => fields p
    | _ => false

/-- The variable, or the field of one, that the place `p` is or lies in. -/
def standingPart : Place → Place
  | .index p _ | .transferred p => standingPart p
  | .field p f => if standingPart p == p then .field p f else standingPart p
  | p => p

/-- The target of a `with`: how it binds, and the pattern, a name or a
place as an expression. -/
abbrev WithTarget := PatternKind × Expr

/-- The variable that the target `e`, a call, gives a part of: that of its
first argument that is a place. -/
def calledPart : Expr → Option Place
  | .call _ args => args.findSome? fun | .place p => some (standingPart p) | _ => none
  | .method p .. => some (standingPart p)
  | _ => none

/-- The value `e` that `__enter__` returns, as the place that the program names
takes it: from the variable `storedName` or straight from the call, which
inference decides by its type (`TyEnv.entering`). -/
def storedValue (e : Expr) : Expr := .call "$stored" [e, .place (.var storedName)]

/-- The statements by which the target `t` takes the value `e`, and the
place that then holds it, if one does. -/
def bindEntered (t : Option WithTarget) (e : Expr) : List Stmt × Option Place :=
  match t with
  | none | some (_, .place (.var "_")) =>
    ([.decl enteredName .unknown (some e)], some (.var enteredName))
  | some (k, .call "$tuple" ps) => (unpackStmts k ps .unknown e, some (.var unpackName))
  | some (.ref, .place (.var x)) => ([.refDecl x e], some (.var x))
  | some (_, .place (.var x)) => ([.decl x .unknown (some e)], some (.var x))
  | some (_, .place p) => (store p, some (standingPart p))
  | some (_, p) => (store (.deref "$refTarget" p), calledPart p)
where
  /-- The statements by which the place `p` takes the value. -/
  store (p : Place) : List Stmt := [.decl storedName .unknown (some e), .assign p (storedValue e)]

/-- The manager of a `with`, as the program writes it: the statements that
hold it, and the place where it then is. -/
def heldManager (e : Expr) : List Stmt × Place :=
  match standsAt? e with
  | some p => ([], p)
  | none => ([.decl managerName .unknown (some e)], .var managerName)

/-- The statement that `with M as x: body` is, given what holds the manager,
`held` (`heldManager`), and what the target takes, `taken`
(`bindEntered`). -/
def withForm (held : List Stmt × Place) (taken : List Stmt × Option Place) (body : List Stmt) : Stmt :=
  .ifElse withHead
    (held.1 ++ [.ifElse (withinHead held.2)
      (taken.1 ++ [.ifElse (bodyHead taken.2) body []]) []]) []

end MojoGrimoire.Parse
