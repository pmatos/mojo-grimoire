import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Check.Binding
import MojoGrimoire.Check.TraitDecls

/-!
The binding of a call's arguments to the parameters of its callee (#1740).

Inference binds the arguments of a call that gives one by keyword, or whose
callee has a parameter list with a marker, before it infers the call. The
bound call passes its arguments by position, one for each parameter, the
default value of a parameter included, and names the one declaration it
runs (`boundCallee`). When they do not bind, the call names the reason
(`misboundCallee`), which the checker reports once the arguments are typed.
A call of an overloaded name drops the declarations that its arguments do
not bind to and ranks the rest by the arguments given, as for a call by
position; a construction has several initializers, so that one whose
arguments do not bind fits none (`noMatchName`).

The names come from the declaration that the call sees: a function's or a
method's own, the fields' of a fieldwise initializer, and those that a
function type gives.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A declaration that a call may run, with its parameters as the call sees
them, each beside its type and convention. -/
structure Callee where
  cand : Candidate
  params : List (Param × Formal)

/-- The parameters `ps` of the declaration that `key` names in
`Program.defaults`, each with what a call sees of it. -/
def formalParams (prog : Program) (key : Name) (ps : List Param) : List (Param × Formal) :=
  (ps.filter (·.conv != .out)).zip
    (formals ((prog.markers.lookup key).getD {}) ((prog.defaults.lookup key).getD []) ps)

/-- Whether a call by position of one of the declarations `cs` must be bound
too: one has a parameter that such a call may not fill, or, among several,
one that it may leave out. -/
def marked (cs : List Callee) : Bool :=
  cs.any fun c => c.params.any fun (_, p) =>
    p.kind == .keyword || cs.length > 1 && p.default.isSome

/-- The declarations that a call of the free function `f` may run. -/
def funCallees (prog : Program) (f : Name) : List Callee :=
  let cands : List Candidate := match funCandidates prog f with
    | [] =>
      let g := (decodeInstance f).elim f (·.1)
      ((findFun prog g).map fun fd => ⟨f, fd⟩).toList
    | cs => cs
  cands.map fun c => ⟨c, formalParams prog ((decodeInstance c.name).elim c.name (·.1)) c.fd.params⟩

/-- The declarations that a call of the method `m` of the struct `s` may
run, the receiver among their parameters. -/
def methodCallees (prog : Program) (s m : Name) : List Callee :=
  let cands : List Candidate := match methodCandidates prog (.struct s) m with
    | [] => (((findStruct prog s).bind (findMethod · m)).map fun fd => ⟨m, fd⟩).toList
    | cs => cs
  let key (n : Name) := s ++ "." ++ n
  cands.map fun c => ⟨c, formalParams prog (key c.name) c.fd.params⟩

/-- The declarations that a call of the method `m` of the struct `s` may
run, where `views` gives the archetype that `s` stands for, if any: the
one that meets the archetype's requirement, with the names of the
archetype's parameters. -/
def viewCallees (prog : Program) (views : List (Name × Name)) (s m : Name) : List Callee :=
  let cs := methodCallees prog s m
  match (views.lookup s).map fun a => (a, methodCallees prog a m) with
  | some (a, [r]) =>
    match cs.find? fun c => fitsRequirement prog a s r.cand.fd c.cand.fd with
    | some c => [⟨c.cand, (c.params.zip r.params).map fun ((p, _), (_, f)) => (p, f)⟩]
    | none => cs
  | _ => cs

/-- The initializers that a construction of the struct `sd` may run
(`initCandidates`): its own, and the one that `@fieldwise_init` synthesizes, whose parameters have
the names of the fields. -/
def initCallees (prog : Program) (sd : StructDecl) : List Callee :=
  let written := sd.earlierInits ++ sd.init.toList
  (initCandidates prog sd).zipIdx.map fun (c, i) => ⟨c, match written[i]? with
    | some fd => formalParams prog (overloadName (sd.name ++ ".__init__") i) fd.params
    | none => formalParams prog "" c.fd.params⟩

/-- What binding a call gives: the declaration it runs, with an argument
for each parameter; the reason why the arguments do not bind to the only
one; none that fits among several; or several that fit equally well. -/
inductive Bound where
  | call (f : Name) (args : List Expr)
  | misbound (why : Misbinding)
  | noneFit
  | ambiguous

/-- When an argument is evaluated: with the later steps of the call, as a
literal or a place is; before them, though it changes nothing, as an
operator on numbers does; or before them, with what it does or reports. -/
inductive Early where
  | late
  | pure
  | effect
  deriving DecidableEq

/-- When the argument `e` is evaluated (`Early`). A subscript may call a
getter, and a place of no known type is an error, which counts where it
stands. -/
def TyEnv.early (prog : Program) (env : TyEnv) : Expr → Early
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => .late
  | .place p | .transfer p =>
    if indexFree p && (inferExpr prog env .unknown (.place p)).2.isSome then .late else .effect
  | .list _ es => if (earlyAll prog env es).all (· == .late) then .late else .effect
  | e@(.unary _ a) => if scalar e && env.early prog a != .effect then .pure else .effect
  | e@(.binary _ a b) =>
    if scalar e && scalar a && scalar b && env.early prog a != .effect &&
      env.early prog b != .effect then .pure else .effect
  | _ => .effect
where
  /-- Whether `e` has a number type, `Bool` or a literal's. -/
  scalar (e : Expr) : Bool := (inferExpr prog env .unknown e).2.any fun t => t.isNum || t == .bool
  /-- Whether the place `p` holds no subscript and no call. -/
  indexFree : Place → Bool
    | .var _ => true
    | .field p _ | .transferred p => indexFree p
    | .index .. | .deref .. => false
  /-- When each of the arguments `es` is evaluated. -/
  earlyAll (prog : Program) (env : TyEnv) : List Expr → List Early
    | [] => []
    | e :: es => env.early prog e :: earlyAll prog env es

/-- Whether the order in which the arguments are evaluated differs from the
order of their parameters, where `turns` gives the parameter of each in the
order of the text and `early` when each is evaluated: some are evaluated
before the later steps out of that order, and one of them has an effect. -/
def outOfTurn (turns : List Nat) (early : List Early) : Bool :=
  let ts := ((turns.zip early).filter (·.2 != .late))
  ts.any (·.2 == .effect) && (ts.map (·.1)).mergeSort != ts.map (·.1)

/-- The call of the declaration `f` with the values `args`, whose parameters
`ps` are filled as `filled` tells (`bindArgs`), the others by their default
values: with an argument for each parameter in its place, or, where the
order of the text matters (`outOfTurn`), as the text gives them, the default
values last (`turnedCallee`). -/
def boundTo (prog : Program) (env : TyEnv) (f : Name) (ps : List (Param × Formal))
    (filled : List (Option Nat)) (args : List Expr) : Name × List Expr :=
  let given := (ps.zip filled).zipIdx.filterMap fun ((_, i), j) => i.bind fun i =>
    (args[i]?).map fun e => (i, j, e)
  let given := given.mergeSort fun a b => a.1 ≤ b.1
  if outOfTurn (given.map (·.2.1)) (given.map fun g => env.early prog g.2.2) then
    let rest := (ps.zip filled).zipIdx.filterMap fun (((_, p), i), j) =>
      if i.isSome then none else p.default.map (j, ·)
    let all := given.map (·.2) ++ rest
    (turnedCallee (all.map (·.1)) f, all.map (·.2))
  else (f, (ps.zip filled).filterMap fun ((_, p), i) => (i.bind (args[·]?)) <|> p.default)

/-- The declaration that a call runs, with its arguments. -/
def Bound.ofCall (c : Name × List Expr) : Bound := .call c.1 c.2

/-- Binds the values `args`, given by the names `names`, to the parameters
of the declarations `cs`. `known` gives what a call knows of each value,
and of the receiver of a method, to rank several (`pickBound`). -/
def bindTo (prog : Program) (env : TyEnv) (cs : List Callee) (names : List (Option Name)) (args : List Expr)
    (known : Thunk (List ResArg)) (receiver : Option ResArg := none) : Bound :=
  match cs with
  | [c] => match bindArgs (c.params.map (·.2)) names with
    | .ok filled => .ofCall (boundTo prog env c.cand.name c.params filled args)
    | .error why => .misbound why
  | cs =>
    let binding := cs.filterMap fun c =>
      (bindArgs (c.params.map (·.2)) names).toOption.map (c, ·)
    let self := fun (c : Callee) => receiver.toList.filterMap fun r =>
      (c.cand.fd.params.find? (·.conv != .out)).map (·, r)
    let given := binding.map fun (c, filled) => (c.cand, self c ++
      (c.params.zip filled).filterMap fun ((prm, _), i) =>
        (i.bind (known.get[·]?)).map (prm, ·))
    match pickBound prog given with
    | .one c => match binding.find? (·.1.cand.name == c.name) with
      | some (b, filled) => .ofCall (boundTo prog env c.name b.params filled args)
      | none => .noneFit
    | .noneFit => .noneFit
    | .ambiguous => .ambiguous

/-- What a call knows of the value `e` (`TyEnv.resArg`). -/
def TyEnv.knownArg (prog : Program) (env : TyEnv) (e : Expr) : ResArg :=
  let (e, t) := inferExpr prog env .unknown e
  env.resArg prog e t

/-- The parameters of a value of a function type, as a call sees them: one
written with no name is positional-only. -/
def valueFormals (ps : FnParams) : List (Param × Formal) :=
  (fnParamList ps).map fun p => (p, ⟨p.name, if p.name == "" then .positional else .regular, none⟩)

/-- The construction `S(copy=e)` or `S(move=e)` of a value of the struct
`sd` from another: the copy or the transfer of the place `e` (#1594). -/
def copyOrMove (prog : Program) (env : TyEnv) (sd : StructDecl) (x : Name) (e : Expr) :
    Option Expr :=
  let t := Ty.struct sd.name
  match x, e with
  | "copy", .place p =>
    if (inferPlace prog env p).ty == some t && copyingOf prog t != .none then some (.copy p) else none
  | "move", .transfer p =>
    if (inferPlace prog env p).ty == some t then some (.transfer p) else none
  | _, _ => none

/-- The call of `f` with the arguments `args`, whose own calls are bound. A
callee that nothing declares takes the values alone, and the checker
reports it. A function of the standard library keeps the keywords, which
are outside the subset. -/
def bindCall (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) : Expr :=
  let (names, values) := (args.map splitKeyword).unzip
  let known := Thunk.mk fun _ => values.map (env.knownArg prog)
  let plain := names.all (·.isNone)
  let single (ps : List (Param × Formal)) :=
    if plain && !ps.any (·.2.kind == .keyword) then Expr.call f args else
    match bindArgs (ps.map (·.2)) names with
    | .ok filled =>
      let (g, vs) := boundTo prog env f ps filled values
      .call (boundCallee g) vs
    | .error why => .call (misboundCallee why) values
  if (boundName? f).isSome || f.startsWith "$" then .call f args else
  match env.lookup f with
  | some (.fn ps _ _) => single (valueFormals ps)
  | some t => match declaredMethod prog (some t) "__call__" with
    | some (s, fd) => single ((formalParams prog (s ++ ".__call__") fd.params).drop 1)
    | none => .call f values
  | none =>
    match calleeStruct prog f with
    | some sd =>
      let cs := initCallees prog sd
      if plain && !marked cs || cs.isEmpty then .call f values else
      let failed := Expr.call (noMatchName (methodCallee f "__init__")) values
      match bindTo prog env cs names values known with
      | .call g vs => .call (boundCallee g) vs
      | .ambiguous => .call (ambiguousName f) values
      | _ => match names, values with
        | [some x], [e] => (copyOrMove prog env sd x e).getD failed
        | _, _ => failed
    | none =>
      let cs := funCallees prog f
      if cs.isEmpty then
        if builtinName prog f then .call f args else .call f values
      else if plain && !marked cs then .call f args else
      match bindTo prog env cs names values known with
      | .call g vs => .call (boundCallee g) vs
      | .misbound why => .call (misboundCallee why) values
      | .noneFit => .call (noMatchName f) values
      | .ambiguous => .call (ambiguousName f) values

/-- The call `p.m(args)`, whose own calls are bound: of a method called on
its struct, `S.m(…)`, whose receiver is an argument like any other; of a
method of a value; or of a value that a field holds. A method of the
standard library keeps the keywords, as in `bindCall`. -/
def bindMethod (prog : Program) (env : TyEnv) (p : Place) (m : Name) (args : List Expr) : Expr :=
  let (names, values) := (args.map splitKeyword).unzip
  let known := Thunk.mk fun _ => values.map (env.knownArg prog)
  let plain := names.all (·.isNone)
  if (boundName? m).isSome then .method p m args else
  let (views, m) := viaParts m
  let unbound := match p with
    | .var x => if (env.lookup x).isNone then (findStruct prog x).map fun (sd : StructDecl) => sd.name else none
    | _ => none
  match unbound with
  | some s =>
    let cs := viewCallees prog views s m
    if plain && !marked cs then .method p m args else
    if cs.isEmpty then .method p m values else
    match bindTo prog env cs names values known with
    | .call g vs => let (ts, g) := calleeTurns g
      .call (boundCallee (turnedCallee ts (methodCallee s g))) vs
    | .misbound why => .call (misboundCallee why) values
    | .noneFit => .call (noMatchName (methodCallee s m)) values
    | .ambiguous => .call (ambiguousName (methodCallee s m)) values
  | none =>
    let (recv, t) := inferExpr prog env .unknown (.place p)
    match t with
    | some (.struct s) =>
      let cs := (viewCallees prog views s m).map fun c => { c with params := c.params.drop 1 }
      if plain && !marked cs then .method p m args else
      if cs.isEmpty then
        match (fieldOf prog (.struct s) m).toOption with
        | some (.fn ps _ _) =>
          match bindArgs ((valueFormals ps).map (·.2)) names with
          | .ok filled =>
            let (g, vs) := boundTo prog env m (valueFormals ps) filled values
            .method p g vs
          | .error why => .method p (misboundCallee why) values
        | _ => .method p m values
      else
      match bindTo prog env cs names values known (some (env.resArg prog recv t)) with
      | .call g vs => match calleeTurns g with
        | ([], g) => .method p (boundCallee g) vs
        | (ts, g) =>
          let recv := match p with | .transferred q => Expr.transfer q | p => .place p
          .call (boundCallee (turnedCallee (turnsAfter 1 ts) (methodCallee s g))) (recv :: vs)
      | .misbound why => .method p (misboundCallee why) values
      | .noneFit => .method p (noMatchName m) values
      | .ambiguous => .method p (ambiguousName m) values
    | some _ => .method p m args
    | none => .method p m values

/-- The operation `a op b`, whose own calls are bound. An operator gives its
operand by position, so a method of the left one that takes it by its name
alone lacks it. -/
def bindBinary (prog : Program) (env : TyEnv) (op : BinOp) (a b : Expr) : Expr :=
  if prog.markers.isEmpty then .binary op a b else
  match (inferExpr prog env .unknown a).2 with
  | some (.struct s) => match methodCallees prog s (binaryMethod op) with
    | [c] => match bindArgs (c.params.map (·.2)) [none, none] with
      | .error why => .call (misboundCallee why) [a, b]
      | .ok _ => .binary op a b
    | _ => .binary op a b
  | _ => .binary op a b

/-- The place `p`, which is read and whose own calls are bound. A subscript
gives its index by position, so a getter that takes it by its name alone
lacks it. -/
def bindGetter (prog : Program) (env : TyEnv) (p : Place) : Place :=
  if prog.markers.isEmpty then p else match p with
  | .index q i => match (inferPlace prog env q).ty with
    | some (.struct s) => match methodCallees prog s "__getitem__" with
      | [c] => match bindArgs (c.params.map (·.2)) [none, none] with
        | .error why => .index q (.call (misboundCallee why) [i])
        | .ok _ => p
      | _ => p
    | _ => p
  | p => p

mutual
/-- The place `p` with the calls in it bound. -/
def bindPlace (prog : Program) (env : TyEnv) : Place → Place
  | .var x => .var x
  | .field p f => .field (bindPlace prog env p) f
  | .index p i => .index (bindPlace prog env p) (bindExpr prog env i)
  | .transferred p => .transferred (bindPlace prog env p)
  | .deref x e => .deref x (bindExpr prog env e)

/-- The expression `e` with the calls in it bound, inner ones first. -/
def bindExpr (prog : Program) (env : TyEnv) : Expr → Expr
  | .place p => .place (bindGetter prog env (bindPlace prog env p))
  | .transfer p => .transfer (bindPlace prog env p)
  | .copy p => .copy (bindPlace prog env p)
  | .call f args => bindCall prog env f (bindList prog env args)
  | .method p m args => bindMethod prog env (bindPlace prog env p) m (bindList prog env args)
  | .unary op a => .unary op (bindExpr prog env a)
  | .binary op a b => bindBinary prog env op (bindExpr prog env a) (bindExpr prog env b)
  | .list t es => .list t (bindList prog env es)
  | .listInit t es => .listInit t (bindList prog env es)
  | .callValue t c args => .callValue t (bindExpr prog env c) (bindList prog env args)
  | .withDrops e pre early post => .withDrops (bindExpr prog env e) pre early post
  | .temp x e => .temp x (bindExpr prog env e)
  | e => e

/-- The expressions `es` with the calls in them bound. -/
def bindList (prog : Program) (env : TyEnv) : List Expr → List Expr
  | [] => []
  | e :: es => bindExpr prog env e :: bindList prog env es
end

/-- The statement `st` with the calls in its own expressions bound, but not
those in the blocks it holds. A call that is bound stays as it is. -/
def bindCalls (prog : Program) (env : TyEnv) : Stmt → Stmt
  | .decl x t init => .decl x t (init.map (bindExpr prog env))
  | .refDecl x e => .refDecl x (bindExpr prog env e)
  | .assign p e => .assign (bindPlace prog env p) (bindExpr prog env e)
  | .expr e => .expr (bindExpr prog env e)
  | .discard e => .discard (bindExpr prog env e)
  | .print args =>
    let args := bindList prog env args
    if args.any (fun e => (splitKeyword e).1.isSome) &&
        ((env.lookup "print").isSome || !builtinPrint prog) then
      .expr (bindCall prog env "print" args)
    else .print args
  | .ret value => .ret (value.map (bindExpr prog env))
  | .ifElse c a b => .ifElse (bindExpr prog env c) a b
  | .whileLoop c body => .whileLoop (bindExpr prog env c) body
  | st => st

end MojoGrimoire.Parse
