import MojoGrimoire.Elab.Live
import MojoGrimoire.Check.Ref

/-!
The slots that each reference of a function body may point into.

A reference bound with `ref r = e` points into the slots of the place `e`,
or, when `e` calls a function or a method that returns a reference, into
the slots of the arguments passed to the parameters its origin names, the
receiver of a method among them; an argument that is such a call points
into the slots of its own origin arguments. Elaboration counts
every use of `r` as a use of those slots, so that the values a reference
may point into live as long as it is used: Mojo extends their lifetimes to
the reference's last use. Binding the reference is no use of a bare or
field place, though: a binding that nothing uses keeps no value alive,
while a subscript or `q^` on the way is read.

To find the signature of the method a call names, elaboration needs the
type of the receiver. It follows the types of the variables declared so far, which a
body that the checker accepts gives.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The types of the variables declared so far, by name. -/
abbrev TyEnv := List (Name × Ty)

/-- The type of the place `p`, if the variables `env` give it one. -/
def placeTyOf (prog : Program) (env : TyEnv) : Place → Option Ty
  | .var x => env.lookup x
  | .field p f => (placeTyOf prog env p).bind fun t => (fieldOf prog t f).toOption
  | .index p _ => (placeTyOf prog env p).bind fun t => (indexedOf t).toOption
  | .transferred p => placeTyOf prog env p

/-- The signature of what the expression `e` calls, with its arguments, the
receiver of a method first. -/
def refCallee (prog : Program) (env : TyEnv) : Expr → Option (Signature × List Expr)
  | .call f args => (callSig prog f).toOption.map (·, args)
  | .method p m args =>
    ((placeTyOf prog env p).bind fun t => (methodSig prog t m args.length).toOption).map
      (·, .place p :: args)
  | _ => none

mutual
/-- The slots that the located operand `e` may point into: those of a place,
or those of the origin arguments of a call that returns a reference, the
receiver of a method among them, which may be such a call in turn. -/
def locSlots (prog : Program) (sl : Slots) (env : TyEnv) : Expr → List Place
  | .place p => sl.of p
  | .call f args =>
    match callSig prog f with
    | .ok sig => originArgs prog sl env (sig.origin.getD []) sig.params args
    | .error _ => []
  | .method p m args =>
    match (placeTyOf prog env p).bind fun t => (methodSig prog t m args.length).toOption with
    | some sig =>
      let os := sig.origin.getD []
      union (if sig.self.any (os.contains ·.name) then sl.of p else [])
        (originArgs prog sl env os sig.params args)
    | none => []
  | .withDrops e _ _ _ => locSlots prog sl env e
  | .temp x _ => sl.of (.var x)
  | _ => []

/-- The slots of the arguments `args` passed to the parameters named `os`
among `params`. -/
def originArgs (prog : Program) (sl : Slots) (env : TyEnv) (os : List Name) :
    List Param → List Expr → List Place
  | prm :: prms, a :: args =>
    let rest := originArgs prog sl env os prms args
    if os.contains prm.name then union (locSlots prog sl env a) rest else rest
  | _, _ => []
end

/-- The slots that the reference `e` names may point into, and its type. -/
def refSlots (prog : Program) (sl : Slots) (env : TyEnv) (e : Expr) :
    List Place × Option Ty :=
  match e with
  | .place p => (sl.of p, placeTyOf prog env p)
  | e => (locSlots prog sl env e, (refCallee prog env e).map (·.1.result))

/-- The slots and types in scope after a statement. A declaration enters
only the remainder of its own block. Each branch inherits the incoming
scope and can bind a reference to its own origins. -/
def scopeAfter (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) : Slots × TyEnv :=
  match s with
  | .decl x t _ => (sl, (x, t) :: env)
  | .refDecl x e =>
    let (os, t) := refSlots prog sl env e
    ({ sl with aliases := (x, os) :: sl.aliases },
      match t with | some t => (x, t) :: env | none => env)
  | _ => (sl, env)

/-- Slots in scope on entry to a body. The caller keeps its mutable
parameters alive across a return. -/
def slotsOf (fieldwise : Option (List Name)) (params : List Param) : Slots :=
  ⟨fieldwise, [], paramSlots [.mutable] params⟩

mutual
/-- The slots live before the statement `s`, given those live after it. A
declaration or an assignment to a whole slot defines it, so it is not live
before unless the value uses it. A `ref` binding uses what its expression
evaluates but not a bare or field place it only locates, so a place whose
last use came earlier dies there, even when an unused reference is bound to
it; a subscript or `q^` on the way is read (`bindUses`). A loop's live slots are those of its
condition, those live after it, and those its body uses before defining
them; one pass through the body reaches that fixed point, since the body's
liveness only adds the slots it uses and keeps or removes the others. A
`return` uses its value and the slots that the caller reads (`kept`). -/
def liveStmt (prog : Program) (sl : Slots) (env : TyEnv) (s : Stmt) (after : List Place) : List Place :=
  match s with
  | .pass | .drop _ | .dropIfPresent _ => after
  | .decl x _ init => union (usesOpt sl init) (diff after [.var x])
  | .refDecl _ e => union (bindUses sl e) after
  | .assign p e =>
    if sl.isSlot p then union (uses sl e) (diff after [p])
    else union (uses sl e) (union (union (sl.of p) (indexUses sl p)) after)
  | .expr e | .discard e => union (uses sl e) after
  | .print args => union (usesList sl args) after
  | .ifElse c a b =>
    union (uses sl c) (union (liveBlock prog sl env a after) (liveBlock prog sl env b after))
  | .whileLoop c body =>
    let start := union (uses sl c) after
    union start (liveBlock prog sl env body start)
  | .ret value => union (usesOpt sl value) sl.kept

/-- The slots live before the block `b`, given those live after it. -/
def liveBlock (prog : Program) (sl : Slots) (env : TyEnv) (b : List Stmt) (after : List Place) : List Place :=
  match b with
  | [] => after
  | s :: rest =>
    let (next, types) := scopeAfter prog sl env s
    liveStmt prog sl env s (liveBlock prog next types rest after)
end

/-- Whether each argument of a call of `f` is passed by value, when it is a
place, as its signature says. `len`, which has none, takes its list by
reference. The standard library's `range` reads its `Int`s by value. -/
def callModes (prog : Program) (f : Name) : List Bool :=
  match callSig prog f with
  | .ok sig => sig.params.map (passedByValue prog)
  | .error _ =>
    if builtinRange prog f then (rangeParams 3).map (passedByValue prog) else []

/-- Whether the receiver `p` of a call of the method `m` with `n` arguments,
and each argument, is passed by value, as the method's signature says. -/
def methodModes (prog : Program) (env : TyEnv) (p : Place) (m : Name) (n : Nat) :
    Bool × List Bool :=
  match (placeTyOf prog env p).bind fun t => (methodSig prog t m n).toOption with
  | some sig => (sig.self.any (passedByValue prog), sig.params.map (passedByValue prog))
  | none => (false, [])

end MojoGrimoire.Elab
