import MojoGrimoire.Elab.Origins
import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.MethodReference
import MojoGrimoire.Check.Overloads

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

/-- The struct whose name the expression `e` is, used as a value. -/
def namedStruct? : Expr → Option Name
  | .call f [] => typeValue? f
  | _ => none

/-- What a value of a struct needs where an operator, or `len`, takes it by
its method `m`, and a list for what its elements hold. The name of a struct
needs that method of the struct. -/
def operandNeeds (prog : Program) (env : TyEnv) (m : Name) (e : Expr) : List Need :=
  if let some s := namedStruct? e then [.member (.struct s) m] else
  match valueTy prog env e with
  | some t => if m != "__len__" || (t matches .list _) then [.member t m] else []
  | none => []

/-- Whether `t` is a container of values that are no containers, such as
`List[S]`, `Optional[S]` or `Tuple[S, Int]`. -/
def plainContainer (prog : Program) (t : Ty) : Bool :=
  let simple : Ty → Bool
    | .list _ | .array _ _ => false
    | .struct s => !isAppliedName s
    | _ => true
  match t with
  | .list t | .array t _ => simple t
  | .struct s => isAppliedName s && (findStruct prog s).all fun sd =>
      sd.fields.all fun (_, t) => simple (match t with
        | .list t => if isOptionalName s then t else .list t
        | t => t)
  | _ => false

/-- What giving the value of `e` to a place of the type `t` needs: what the
structs in `t` hold, when a copy, a transfer or a conversion makes the value.
A value of that very type that a call gives needs nothing more, and one that
may not be copied without `copy` is an error of its own, unless the values in
a container decide that. A value of another type is no list, whatever the
elements are (`plainContainer`), unless it is a literal, whose elements are
converted. -/
def givenNeeds (prog : Program) (env : TyEnv) (t : Ty) (e : Expr) : List Need :=
  if e matches .transfer _ then [.holds t] else
  if valueTy prog env e != some t then
    (if plainContainer prog t && !(e matches .list _ (_ :: _)) then [.fails] else []) ++ [.holds t] else
  match e with
  | .place _ => if copyingOf prog t == .implicit || plainContainer prog t then [.holds t] else []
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

/-- What a choice among overloads knows of the argument `e`. -/
def chosenArg (prog : Program) (env : TyEnv) (e : Expr) : ResArg :=
  let ty := match e with
    | .int _ => some .int
    | .bool _ => some .bool
    | .str s => some (.str s)
    | e => valueTy prog env e
  let taken := if ty matches some (.str _) then some .string else ty
  let initializes (t : Ty) : Bool := (match t with
    | .struct s => findStruct prog s
    | _ => none).any fun (sd : StructDecl) => !sd.implicitInits.isEmpty &&
      (sd.earlierInits ++ sd.init.toList).any fun (fd : FunDecl) => (fd.params.tail.head?.map Param.ty) == taken
  { ty, form := if e matches .place _ then .place true else .value, number := e matches .int _, initializes }

/-- What one overload with the parameters `ps` needs to be tried on the
arguments: for each that is no value of its parameter's type, the struct that
it could convert to, up to the first that does not fit. -/
def triedNeeds : List Param → List ResArg → List Need
  | p :: ps, a :: args =>
    if a.ty == some p.ty then triedNeeds ps args else
    if p.conv == .mutable then [] else
    (match p.ty with
      | .struct s => if isAppliedName s then [] else [.holds p.ty]
      | _ => []) ++ if (argConversions a p).isSome then triedNeeds ps args else []
  | _, _ => []

/-- The initializers of the struct `sd` as a construction calls them. -/
def constructors (sd : StructDecl) : List FunDecl :=
  (sd.earlierInits ++ sd.init.toList).map fun fd => { fd with params := fd.params.tail }

/-- What the choice among the overloads of a call needs: each is tried in the
order of the text, if it takes the number of arguments given. -/
def choiceNeeds (prog : Program) (env : TyEnv) (overloads : List FunDecl) (args : List Expr) : List Need :=
  if overloads.length < 2 then [] else
  let given := args.map (chosenArg prog env)
  overloads.flatMap fun fd => if fd.params.length == args.length then triedNeeds fd.params given else []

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

/-- What the function value `f` needs when it stands for a method, whose name it
holds after that of its struct: the method. -/
def methodNeed? (prog : Program) (f : Name) : Option Need := do
  let (_, [s, m]) ← decodeInstance f | none
  guard ((← findStruct prog s).methods.any (baseName ·.name == m))
  return .member (.struct s) m

mutual
/-- What evaluating the expression `e` needs, where it stands as an operand
that is only read. -/
def Expr.needs (prog : Program) (env : TyEnv) : Expr → List Need
  | .int _ | .num _ | .bool _ | .str _ => []
  | .place p => Place.needs prog env p
  | .transfer p => Place.needs prog env p
  | .copy p => Place.needs prog env p ++ ((placeTyOf prog env p).map Need.holds).toList
  | .call f args =>
    let given := fun (_ : Unit) => Expr.argNeeds prog env args
    let passed := passedNeeds prog env (calledParams prog env (.call f args)) args ++
      failedCall prog env f args
    match calleeMethod (soughtName f) with
    | some (s, m, _) =>
      let s := (typeValue? s).getD s
      let overloads := if m == "__init__" then ((findStruct prog s).map constructors).getD []
        else (methodCandidates prog (.struct s) (baseName m)).map (·.fd)
      let passed := choiceNeeds prog env overloads args ++ passed
      if let some getter := (getterFor (baseName m)) <|> (setterFor (baseName m)).map fun _ => baseName m then
        -- A subscript has its receiver first, and an assigned one its getter too.
        match args with
        | [] => []
        | r :: rest => Expr.needs prog env r ++ [.member (.struct s) getter, .member (.struct s) m] ++
          Expr.argNeeds prog env rest ++ passed
      else if resolvedEarly f then .member (.struct s) m :: given () ++ passed
      else given () ++ .member (.struct s) m :: passed
    | none =>
      let g := soughtName (calleeName f)
      match env.lookup g with
      | some t => .member t "__call__" :: given ()
      | none =>
        let struct := findStruct prog (baseName g)
        let made := struct.map fun sd => Need.holds (.struct sd.name)
        let overloads := match struct with
          | some sd => constructors sd
          | none => (funCandidates prog (baseName g)).map (·.fd)
        let measured := if g == "len" then args.flatMap (operandNeeds prog env "__len__") else []
        .name ((typeValue? g).getD g) :: bracketNeeds prog f ++ made.toList ++ given () ++
          choiceNeeds prog env overloads args ++ passed ++ measured
  | .method p m args =>
    let r := match p with
      | .var x => if (env.lookup x).isNone then some (Ty.struct x) else env.lookup x
      | p => placeTyOf prog env p
    let overloads := (r.map (methodCandidates prog · (baseName (soughtName m)))).getD []
    Place.needs prog env p ++ (r.map (Need.member · (soughtName m))).toList ++ Expr.argNeeds prog env args ++
      choiceNeeds prog env (overloads.map (·.fd)) (.place p :: args) ++ passedNeeds prog env (calledParams prog env (.method p m args)) args
  | .unary _ a => Expr.needs prog env a ++ operandNeeds prog env "__neg__" a
  | .binary op a b =>
    let m := binaryMethod op
    Expr.needs prog env a ++ Expr.needs prog env b ++ operandNeeds prog env m a ++
      operandNeeds prog env (if op == .and || op == .or then m else reflectedMethod op) b
  | .list t es => Expr.argNeeds prog env es ++ [.type t, .holds t]
  | .listInit t es => .type (.list t) :: Expr.argNeeds prog env es ++ [.holds t]
  | .withDrops a .. | .temp _ a => Expr.needs prog env a
  | .funRef f => match referencedMethod? f, methodNeed? prog f with
    | some (m, owner), _ => (owner.map fun s => Need.member (.struct s) m).toList
    | none, some n => [n]
    | none, none => .name (if isAmbiguousName f then markedBaseName f else soughtName (calleeName f)) :: bracketNeeds prog f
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
    let t := match p with
      | .var x => if (env.lookup x).isNone then some (Ty.struct x) else env.lookup x
      | p => placeTyOf prog env p
    Place.needs prog env p ++ Expr.needs prog env i ++ (t.map (Need.member · (getterOf i))).toList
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

/-- The getters that the written type `t` calls, where its brackets follow the
name of one of the parameters `seen` and not of a type: those of the struct that
the parameter is, each the struct and the index of the method. -/
def gettersIn (prog : Program) (seen : List Param) (t : Ty) : List (StructDecl × Nat) :=
  let head := match t with
    | .list _ => "List"
    | .array .. => "Array"
    | .struct s => if s.contains '[' then ((s.splitOn "[").headD "") else ""
    | _ => ""
  ((seen.find? (·.name == head)).bind fun p => findStruct prog (typeName p.ty)).elim [] fun sd =>
    (sd.methods.zipIdx.filter (baseName ·.1.name == "__getitem__")).map fun (_, j) => (sd, j)

end MojoGrimoire.Check
