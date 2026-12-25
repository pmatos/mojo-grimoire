import MojoGrimoire.Parse.Dispatch

/-!
Transfers that a call borrows (#1594, rules 5 and the `@fieldwise_init`
exception of `tests/sweep/transfers/README.md`).

A transfer `p^` given to a parameter that does not own it, a read or a
`ref` parameter, moves nothing: the callee borrows `p` read-only, and `p`
stays initialized. So does a transfer given to the field of a
`@fieldwise_init` initializer whose type is register-passable and needs
no destruction: the initializer borrows it and copies it into the field.
Once inference has typed a body, this pass writes each such argument as
the borrowed place `p^` (`Place.transferred`), as inference does for the
other operands that borrow a transfer (`borrowedTransfer`). A `mut`
parameter keeps the transfer, which it cannot take.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a value of type `t` is register-passable and needs no
destruction, so that a `@fieldwise_init` initializer borrows it. -/
def borrowedField (prog : Program) (t : Ty) : Bool :=
  (match t with
    | .struct s => (findStruct prog s).any passedInRegisters
    | t => t.byValue) && trivialType (trivialStructs prog.structs) t

/-- The parameters of the call of `f`, each with whether it borrows a
transfer given to it: a read or a `ref` parameter, and a field of a
`@fieldwise_init` initializer that `borrowedField` names. -/
def callBorrows (prog : Program) (f : Name) : List Bool :=
  match callSig prog f with
  | .ok sig =>
    let fieldwise := (calleeStruct prog f).any fun sd => sd.init.isNone && sd.fieldwiseInit
    sig.params.map fun prm =>
      prm.conv == .read || prm.conv == .ref || fieldwise && borrowedField prog prm.ty
  | .error _ => []

/-- The parameters of a call through a value of type `t`, as `callBorrows`. -/
def valueBorrows : Ty → List Bool
  | .fn ps _ _ => (MojoGrimoire.Check.fnParamList ps).map fun prm => prm.conv == .read || prm.conv == .ref
  | _ => []

/-- The arguments `args`, a transfer among them borrowed where `bs` says. -/
def borrowArgs : List Bool → List Expr → List Expr
  | b :: bs, a :: args => (if b then borrowedTransfer a else a) :: borrowArgs bs args
  | _, args => args

mutual
/-- The place `p` with the transfers that calls in its indices borrow, and the call
whose result it names, written as borrowed places. -/
def borrowPlace (prog : Program) (env : TyEnv) : Place → Place
  | .field p f => .field (borrowPlace prog env p) f
  | .index p i => .index (borrowPlace prog env p) (borrowExpr prog env i)
  | .transferred p => .transferred (borrowPlace prog env p)
  | .deref x e => .deref x (borrowExpr prog env e)
  | p => p

/-- The expression `e` with each transfer that a call borrows written as
a borrowed place (`callBorrows`), inner calls first. -/
def borrowExpr (prog : Program) (env : TyEnv) : Expr → Expr
  | .call f es => .call f (borrowArgs (callBorrows prog f) (borrowExprs prog env es))
  | .method p m es =>
    let bs := ((env.placeTy prog p).bind fun t => (methodSig prog t m es.length).toOption).elim []
      fun sig => sig.params.map fun prm => prm.conv == .read || prm.conv == .ref
    .method (borrowPlace prog env p) m (borrowArgs bs (borrowExprs prog env es))
  | .callValue t c es => .callValue t (borrowExpr prog env c) (borrowArgs (valueBorrows t) (borrowExprs prog env es))
  | .list t es => .list t (borrowExprs prog env es)
  | .listInit t es => .listInit t (borrowExprs prog env es)
  | .unary op a => .unary op (borrowExpr prog env a)
  | .binary op a b => .binary op (borrowExpr prog env a) (borrowExpr prog env b)
  | .place p => .place (borrowPlace prog env p)
  | .transfer p => .transfer (borrowPlace prog env p)
  | .copy p => .copy (borrowPlace prog env p)
  | e => e

/-- The expressions `es`, each as `borrowExpr` gives it. -/
def borrowExprs (prog : Program) (env : TyEnv) : List Expr → List Expr
  | [] => []
  | e :: es => borrowExpr prog env e :: borrowExprs prog env es
end

/-- The type of what the reference `e` names: a place, or what a call gives. -/
def namedTy (prog : Program) (env : TyEnv) : Expr → Option Ty
  | .place p => env.placeTy prog p
  | .call f _ => (callSig prog f).toOption.map (·.result)
  | .method p m es => do (← (methodSig prog (← env.placeTy prog p) m es.length).toOption).result
  | _ => none

mutual
/-- The statement `s` with the transfers that its calls borrow written as
borrowed places. -/
def borrowStmt (prog : Program) (env : TyEnv) : Stmt → Stmt
  | .decl x t init => .decl x t (init.map (borrowExpr prog env))
  | .refDecl x e => .refDecl x (borrowExpr prog env e)
  | .assign p e => .assign (borrowPlace prog env p) (borrowExpr prog env e)
  | .expr e => .expr (borrowExpr prog env e)
  | .discard e => .discard (borrowExpr prog env e)
  | .print args => .print (borrowExprs prog env args)
  | .ifElse c a b => .ifElse (borrowExpr prog env c) (borrowBlock prog env a) (borrowBlock prog env b)
  | .whileLoop c body => .whileLoop (borrowExpr prog env c) (borrowBlock prog env body)
  | .ret value => .ret (value.map (borrowExpr prog env))
  | s => s

/-- The block `b`, the types of whose variables and references `env` gives, as
`borrowStmt` gives each statement. -/
def borrowBlock (prog : Program) (env : TyEnv) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    let env' := match s with
      | .decl x t _ => env.push x t
      | .refDecl x e => (namedTy prog env e).elim env (env.push x)
      | _ => env
    borrowStmt prog env s :: borrowBlock prog env' rest
end

/-- The function `fd` with the transfers that its calls borrow written as
borrowed places. -/
def borrowFun (prog : Program) (fd : FunDecl) : FunDecl :=
  { fd with body := borrowBlock prog { vars := fd.params.map fun prm => (prm.name, prm.ty), resolved := [] } fd.body }

/-- The program `prog`, every body as `borrowFun` gives it. -/
def borrowProgram (prog : Program) : Program :=
  let prog := prog.indexed
  { prog with
    index := .mk none
    structs := prog.structs.map fun sd =>
      { sd with init := sd.init.map (borrowFun prog), methods := sd.methods.map (borrowFun prog) }
    funs := prog.funs.map (borrowFun prog) }

end MojoGrimoire.Parse
