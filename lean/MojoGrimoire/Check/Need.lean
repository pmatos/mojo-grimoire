import MojoGrimoire.Elab.Origins
import MojoGrimoire.Check.Generics

/-!
What a statement needs of the program's declarations (#1597).

A declaration is resolved where something first needs it, and only as far
as that use needs it. A name of a function needs the signatures of all its
overloads; the name of a struct, its traits; a value of a struct that is
made, copied, moved or converted to, what the struct holds; and a use of
one of its members, that member with all its overloads besides. The needs
of a statement are listed in the order of its text, but for the name of a
callee, which comes before its arguments, and the method of an operator,
which comes after its operands.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

/-- One thing that a use needs: what the name `x`, no variable, declares; the
names of a written type; what the structs that a value of a type holds are
made of; or the member `m` of a value of a type. A call that fits nothing
fails there, before what the rest of its statement needs. -/
inductive Need where
  | name (x : Name)
  | type (t : Ty)
  | holds (t : Ty)
  | member (t : Ty) (m : Name)
  | fails
  deriving BEq

/-- The type of the value that the expression `e` gives, as far as its needs
depend on it. -/
def valueTy (prog : Program) (env : TyEnv) : Expr → Option Ty
  | .place p | .transfer p | .copy p => placeTyOf prog env p
  | .call f args =>
    match findStruct prog (baseName (calleeName f)) with
    | some sd => some (.struct sd.name)
    | none => (refCallee prog env (.call f args)).map (·.1.result)
  | .method p m args => (refCallee prog env (.method p m args)).map (·.1.result)
  | .list t _ => some t
  | .listInit t _ => some (.list t)
  | .withDrops e .. | .temp _ e => valueTy prog env e
  | _ => none

/-- What a value of a struct needs where an operator, or `len`, takes it by
its method `m`, and a list for what its elements hold. -/
def operandNeeds (prog : Program) (env : TyEnv) (m : Name) (e : Expr) : List Need :=
  match valueTy prog env e with
  | some t => if m != "__len__" || (t matches .list _) then [.member t m] else []
  | none => []

/-- What giving the value of `e` to a place of the type `t` needs: what the
structs in `t` hold, when a copy, a transfer or a conversion makes the value.
A value of that very type that a call gives needs nothing more, and one that
may not be copied without `copy` is an error of its own. -/
def givenNeeds (prog : Program) (env : TyEnv) (t : Ty) (e : Expr) : List Need :=
  if (match e with | .transfer _ => true | _ => valueTy prog env e != some t) then [.holds t] else
  match e with
  | .place _ => if copyingOf prog t == .implicit then [.holds t] else []
  | _ => []

/-- What passing the arguments `args` to the parameters `ps` needs, once they
are evaluated: a copy for a `var` parameter, or a conversion. A transfer to a
parameter of its type needs nothing. -/
def passedNeeds (prog : Program) (env : TyEnv) (ps : List Param) (args : List Expr) : List Need :=
  (ps.zip args).flatMap fun (p, e) =>
    if valueTy prog env e == some p.ty && (p.conv != .owned || e matches .transfer _) then []
    else givenNeeds prog env p.ty e

/-- The parameters of what the expression `e` calls, without the receiver. -/
def calledParams (prog : Program) (env : TyEnv) (e : Expr) : List Param :=
  ((refCallee prog env e).map (·.1.params)).getD []

/-- The name `f` of a call without the mark of one that fits no overload, or
more than one. -/
def soughtName (f : Name) : Name :=
  if isNoMatchName f || isAmbiguousName f then markedBaseName f else f

/-- That the call of `f` with `args` fails, when no overload fits it, more than
one does, or it has another number of arguments than the function takes. -/
def failedCall (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) : List Need :=
  let wrong := isNoMatchName f || isAmbiguousName f ||
    (refCallee prog env (.call f args)).any (·.1.params.length != args.length)
  if wrong then [.fails] else []

/-- What the type arguments in the name `f` of a call need: `List[S]` and the
other types of the library that hold values of `S` need what `S` holds, and `S`
alone needs nothing. -/
def bracketNeeds (prog : Program) (f : Name) : List Need :=
  ((decodeInstance f).map (·.2)).getD [] |>.filterMap fun a =>
    match typeArgTy prog a with
    | .ok (.list t) | .ok (.array t _) => some (.holds t)
    | .ok (.struct s) => if isAppliedName s then some (.holds (.struct s)) else none
    | _ => none

mutual
/-- What evaluating the expression `e` needs, where it stands as an operand
that is only read. -/
def Expr.needs (prog : Program) (env : TyEnv) : Expr → List Need
  | .int _ | .num _ | .bool _ | .str _ => []
  | .place p => Place.needs prog env p
  | .transfer p => Place.needs prog env p
  | .copy p => Place.needs prog env p ++ ((placeTyOf prog env p).map Need.holds).toList
  | .call f args =>
    let given := Expr.argNeeds prog env args
    let passed := passedNeeds prog env (calledParams prog env (.call f args)) args ++
      failedCall prog env f args
    match calleeMethod (soughtName f) with
    | some (s, m, _) =>
      if let some getter := (getterFor (baseName m)) <|> (setterFor (baseName m)).map fun _ => baseName m then
        -- A subscript has its receiver first, and an assigned one its getter too.
        match args with
        | [] => []
        | r :: rest => Expr.needs prog env r ++ [.member (.struct s) getter, .member (.struct s) m] ++
          Expr.argNeeds prog env rest ++ passed
      else if resolvedEarly f then .member (.struct s) m :: given ++ passed
      else given ++ .member (.struct s) m :: passed
    | none =>
      let g := soughtName (calleeName f)
      match env.lookup g with
      | some t => .member t "__call__" :: given
      | none =>
        let made := (findStruct prog (baseName g)).map fun sd => Need.holds (.struct sd.name)
        let measured := if g == "len" then args.flatMap (operandNeeds prog env "__len__") else []
        .name g :: bracketNeeds prog f ++ made.toList ++ given ++ passed ++ measured
  | .method p m args =>
    let r := match p with
      | .var x => if (env.lookup x).isNone then some (Ty.struct x) else env.lookup x
      | p => placeTyOf prog env p
    Place.needs prog env p ++ (r.map (Need.member · (soughtName m))).toList ++ Expr.argNeeds prog env args ++
      passedNeeds prog env (calledParams prog env (.method p m args)) args
  | .unary _ a => Expr.needs prog env a ++ operandNeeds prog env "__neg__" a
  | .binary op a b =>
    let m := binaryMethod op
    Expr.needs prog env a ++ Expr.needs prog env b ++ operandNeeds prog env m a ++
      operandNeeds prog env (if op == .and || op == .or then m else reflectedMethod op) b
  | .list t es => Expr.argNeeds prog env es ++ [.type t, .holds t]
  | .listInit t es => .type (.list t) :: Expr.argNeeds prog env es ++ [.holds t]
  | .withDrops a .. | .temp _ a => Expr.needs prog env a
  | .funRef f => [.name f]
  | .callValue _ c es =>
    Expr.needs prog env c ++ operandNeeds prog env "__call__" c ++ Expr.argNeeds prog env es

/-- What evaluating the arguments `es` needs, from left to right. -/
def Expr.argNeeds (prog : Program) (env : TyEnv) : List Expr → List Need
  | [] => []
  | e :: es => Expr.needs prog env e ++ Expr.argNeeds prog env es

/-- What locating the place `p` needs. -/
def Place.needs (prog : Program) (env : TyEnv) : Place → List Need
  | .var x => if (env.lookup x).isSome then [] else [.name x]
  | .transferred p => Place.needs prog env p
  | .field p f =>
    Place.needs prog env p ++ match p, placeTyOf prog env p with
      | .var x, none => if (env.lookup x).isNone then [.member (.struct x) f] else []
      | _, some t => [.member t f]
      | _, none => []
  | .index p i =>
    Place.needs prog env p ++ Expr.needs prog env i ++ ((placeTyOf prog env p).map (Need.member · (getterOf i))).toList
  | .deref _ e => Expr.needs prog env e
end

/-- What the statement `s` needs, without the statements inside it, and the
types of the variables after it. A test of a struct needs its `__bool__`. -/
def Stmt.needs (prog : Program) (result : Ty) (env : TyEnv) : Stmt → List Need × TyEnv
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => ([], env)
  | .decl x t none => ([.type t], (x, t) :: env)
  | .decl x t (some e) =>
    (.type t :: Expr.needs prog env e ++ givenNeeds prog env t e, (x, t) :: env)
  | .refDecl x e =>
    let t := match e with
      | .place p => placeTyOf prog env p
      | e => valueTy prog env e
    (Expr.needs prog env e, (x, t.getD .unknown) :: env)
  | .assign p e =>
    (Place.needs prog env p ++ Expr.needs prog env e ++
      ((placeTyOf prog env p).map (givenNeeds prog env · e)).getD [], env)
  | .discard e => (Expr.needs prog env e, env)
  | .expr e => (Expr.needs prog env e ++ ((valueTy prog env e).map Need.holds).toList, env)
  | .print es => (Expr.argNeeds prog env es, env)
  | .ret none => ([], env)
  | .ret (some e) => (Expr.needs prog env e ++ givenNeeds prog env result e, env)
  | .ifElse c _ _ | .whileLoop c _ =>
    (Expr.needs prog env c ++ operandNeeds prog env "__bool__" c, env)

/-- What each of the statements `b` needs, those inside a statement right
after it, and the types of the variables after them all. -/
def blockNeeds (prog : Program) (result : Ty) (env : TyEnv) : List Stmt → List (List Need) × TyEnv
  | [] => ([], env)
  | s :: b =>
    let (own, env) := Stmt.needs prog result env s
    let (inside, env) := match s with
      | .ifElse _ yes no =>
        let (y, env) := blockNeeds prog result env yes
        let (n, env) := blockNeeds prog result env no
        (y ++ n, env)
      | .whileLoop _ body => blockNeeds prog result env body
      | _ => ([], env)
    let (rest, env) := blockNeeds prog result env b
    (own :: inside ++ rest, env)

/-- What each statement of the body of the function `fd` needs, in the order
of the text. -/
def bodyNeeds (prog : Program) (fd : FunDecl) : List (List Need) :=
  (blockNeeds prog fd.result (fd.params.map fun p => (p.name, p.ty)) fd.body).1

/-- The first `n` of the statements `b`, those inside a statement counted
right after it, and how many of the `n` are left. -/
def firstStmts : Nat → List Stmt → List Stmt × Nat
  | 0, _ => ([], 0)
  | n, [] => ([], n)
  | n + 1, s :: b =>
    let (s, n) := match s with
      | .ifElse c yes no =>
        let (yes, n) := firstStmts n yes
        let (no, n) := firstStmts n no
        (.ifElse c yes no, n)
      | .whileLoop c body =>
        let (body, n) := firstStmts n body
        (.whileLoop c body, n)
      | s => (s, n)
    let (b, n) := firstStmts n b
    (s :: b, n)

end MojoGrimoire.Check
