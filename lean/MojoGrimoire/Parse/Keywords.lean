import MojoGrimoire.Parse.AllocationCalls
import MojoGrimoire.Parse.Callees
import MojoGrimoire.Parse.CopyCalls
import MojoGrimoire.Parse.FileWrites
import MojoGrimoire.Parse.LibraryKeywords
import MojoGrimoire.Parse.ConversionOrder
import MojoGrimoire.Parse.SystemSource
import MojoGrimoire.Parse.TemplateParts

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
    if foundFreely p && (inferExpr prog env .unknown (.place p)).2.isSome then .late else .effect
  | .method p m es =>
    if givesPointer (inferExpr prog env .unknown (.place p)).2 m && foundFreely p &&
      (earlyAll prog env es).all (· != .effect) then .pure else .effect
  | .list _ es => if (earlyAll prog env es).all (· == .late) then .late else .effect
  | e@(.unary _ a) => if scalar e && env.early prog a != .effect then .pure else .effect
  | e@(.binary _ a b) =>
    if scalar e && scalar a && scalar b && env.early prog a != .effect &&
      env.early prog b != .effect then .pure else .effect
  | _ => .effect
where
  /-- Whether `e` has a number type, `Bool` or a literal's. -/
  scalar (e : Expr) : Bool := (inferExpr prog env .unknown e).2.any fun t => t.isNum || t == .bool
  /-- Whether the method `m` of a value of the type `t` only gives a pointer. -/
  givesPointer (t : Option Ty) (m : Name) : Bool :=
    match t with
    | some (.list _) | some (.array ..) | some (.listIter _ (.view _)) => m == "unsafe_ptr"
    | some (.listIter _ (.pointer ..)) => m == "unsafe_offset"
    | _ => false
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
`ps` are each filled by the argument beside it, if any (`bindArgs`), the others by
their default values: with an argument for each parameter in its place, or, where the
order in which the arguments are made matters (`outOfTurn`), in that order:
as the text gives them, the default values last (`turnedCallee`). A default
value other than a literal has a destructor that may show the order, also
beside an argument that is converted (#1689). -/
def boundTo (prog : Program) (env : TyEnv) (f : Name) (ps : List ((Param × Formal) × Option Nat))
    (args : List Expr) : Name × List Expr :=
  let given := ps.zipIdx.filterMap fun ((_, i), j) => i.bind fun i =>
    (args[i]?).map fun e => (i, j, e)
  let given := given.mergeSort fun a b => a.1 ≤ b.1
  let rest := ps.zipIdx.filterMap fun (((_, p), i), j) =>
    if i.isSome then none else p.default.map (j, ·)
  let all := given.map (·.2) ++ rest
  let converted := hasConversions prog && rest.any (madeConstant ·.2)
  let made := (given.map fun g => if converted then .effect else env.early prog g.2.2) ++
    rest.map fun (_, e) => if computedValue e then .effect else .late
  if outOfTurn (all.map (·.1)) made then
    (turnedCallee (all.map (·.1)) f, all.map (·.2))
  else (f, ps.filterMap fun ((_, p), i) => (i.bind (args[·]?)) <|> p.default)

/-- The declaration that a call runs, with its arguments. -/
def Bound.ofCall (c : Name × List Expr) : Bound := .call c.1 c.2

/-- Binds the values `args`, given by the names `names`, to the parameters
of the declarations `cs`. `known` gives what a call knows of each value,
and of the receiver of a method, to rank several (`pickBound`). -/
def bindTo (prog : Program) (env : TyEnv) (cs : List Callee) (names : List (Option Name)) (args : List Expr)
    (known : Thunk (List ResArg)) (receiver : Option ResArg := none) : Bound :=
  match cs.map (·.spread names) with
  | [c] => match bindArgs (c.params.map (·.2)) names with
    | .ok filled => .ofCall (boundTo prog env c.cand.name (c.packFirst filled) args)
    | .error why => .misbound why
  | cs =>
    let binding := cs.filterMap fun c =>
      (bindArgs (c.params.map (·.2)) names).toOption.map (c, ·)
    let self := fun (c : Callee) => (receiver.filter fun _ => !c.cand.static).toList.filterMap fun r =>
      (c.cand.fd.params.find? (·.conv != .out)).map (·, r)
    let given := binding.map fun (c, filled) => (c.cand, { xs := c.size, keywords := c.keywords }, c.brackets, self c ++
      (c.params.zip filled).filterMap fun ((prm, f), i) => match i with
        | some i => (known.get[i]?).map fun a => (prm, { a with inMemory := c.generic.contains f.name })
        | none => some (prm, defaultArg prm))
    match pickBound prog given receiver.isSome with
    | .one c => match binding.find? (·.1.cand.name == c.name) with
      | some (b, filled) => .ofCall (boundTo prog env c.name (b.packFirst filled) args)
      | none => .noneFit
    | .noneFit => .noneFit
    | .ambiguous => .ambiguous

/-- The call of the standard library's `f`, whose overloads have the
parameters `cs` (`bindLibrary`), if the model binds its arguments. What
`enumerate` starts with keeps its name. -/
def TyEnv.library? (prog : Program) (env : TyEnv) (cs : List (List Formal)) (f : Name)
    (names : List (Option Name)) (values : List Expr) : Option (Name × List Expr × List Nat) :=
  let turned (order : List Nat) : Bool :=
    let given := order.zipIdx.mergeSort fun a b => a.1 ≤ b.1
    outOfTurn (given.map (·.2)) (values.map (env.early prog))
  (bindLibrary cs f names values turned).map fun (g, vs, turns) => match vs with
    | [e, n] => if g == givenCallee ["start"] "enumerate" then ("enumerate", [e, keywordArg "start" n], turns) else (g, vs, turns)
    | _ => (g, vs, turns)

/-- What a call knows of the value `e` (`TyEnv.resArg`). -/
def TyEnv.knownArg (prog : Program) (env : TyEnv) (e : Expr) : ResArg :=
  let (e, t) := inferExpr prog env .unknown e
  env.resArg prog e t

/-- The parameters of a value of a function type, as a call sees them. -/
def valueFormals (ps : FnParams) : List (Param × Formal) := (fnParamList ps).zip ps.formals

/-- The parameters of the function type that the field `m` of a value of the
type `t` holds, if it holds one. -/
def fieldFormals (prog : Program) (t : Ty) (m : Name) : List (Param × Formal) :=
  match (fieldOf prog t m).toOption with
  | some (.fn ps _ _) => valueFormals ps
  | _ => []

/-- Whether a call of a value whose parameters are `ps` must be bound, though
its `n` arguments are given by position: some parameter takes only its name,
or is left its default value. -/
def bindsValue (ps : List (Param × Formal)) (n : Nat) : Bool :=
  ps.any fun (_, p) => p.kind == .keyword || p.default.isSome && n < ps.length

/-- The call of the value `c`, whose own calls are bound, as are those of
its arguments `args`: with an argument for each parameter of its type. The
type is unknown until the call is bound. -/
def bindValueCall (prog : Program) (env : TyEnv) (c : Expr) (args : List Expr) : Expr :=
  let (names, values) := (args.map splitKeyword).unzip
  let plain := names.all (·.isNone)
  match (inferExpr prog env .unknown c).2 with
  | some t@(.fn ps _ _) =>
    let formals := valueFormals ps
    if plain && !bindsValue formals args.length then .callValue t c args else
    match bindArgs (formals.map (·.2)) names with
    | .ok filled =>
      let (f, vs) := boundTo prog env "" (formals.zip filled) values
      if (calleeTurns f).1.isEmpty then .callValue t c vs else .callValue t c args
    | .error why => .call (misboundCallee why) (c :: values)
  | some _ => .callValue .unknown c values
  | none => .callValue .unknown c args

/-- The arguments `args` of a search in a list without the position where it stops
when that is `None`, which is its end. -/
def withoutStop (args : List Expr) : List Expr :=
  (args.zipIdx.filter fun (a, i) =>
    let (x, e) := splitKeyword a
    !((e matches .place (.var "None") | .call "$none" []) && (x == some "stop" || x.isNone && i == 2))).map (·.1)

/-- The function that the call `f(args)` of a library's function on paths runs:
its form that takes texts (`textForm`) if one of the arguments is a place that
holds a `String` and none is a path. -/
def pathCallee (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) : Name :=
  if !prog.funs.any (·.name == textForm f) || (env.lookup f).isSome then f else
  let kinds := args.map fun e => (e, (inferExpr prog env .unknown (splitKeyword e).2).2)
  let place := kinds.any fun (e, t) => t == some .string && (splitKeyword e).2 matches .place _
  let path := kinds.any fun (_, t) => t matches some (.struct _)
  if place && !path then textForm f else f

/-- The call `p.m(args)`, whose own calls are bound: `Codepoint.ord(t)`, which is
`Codepoint(t)`, or `Codepoint.from_u32(n)` (#1820); of a method called on its struct,
`S.m(…)`, whose receiver is an argument like any other; of a method of a value; or of
a value that a field holds. A static method called through a value is one called on
its struct, once the value is found (`throughValueCall`, #1819). A method of the
standard library keeps the keywords, as in `bindCall`. -/
def bindMethod (prog : Program) (env : TyEnv) (p : Place) (m : Name) (args : List Expr) : Expr :=
  let args := if m == "index" || m == "try_index" then withoutStop args else args
  let (names, values) := (args.map splitKeyword).unzip
  let known := Thunk.mk fun _ => values.map (env.knownArg prog)
  let plain := names.all (·.isNone)
  if (boundName? m).isSome then .method p m args else
  let (views, m) := viaParts m
  let unbound := match p with
    | .var x => if (env.lookup x).isNone then (findStruct prog x).map fun (sd : StructDecl) => sd.name else none
    | _ => none
  if p == .var "Codepoint" && m == "ord" && (env.lookup "Codepoint").isNone && builtinName prog "Codepoint" then
    .call "Codepoint" values else
  if p == .var "Codepoint" && m == "from_u32" && (env.lookup "Codepoint").isNone && builtinName prog "Codepoint" then
    .call (stringCallee (textFunctionName m)) values else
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
    match if t == some staticText then some .string else t with
    | some (.struct s) =>
      if let some e := writeText? prog env s p m names values then e else
      if plain && m == "write" && conformsTo prog (.struct s) "Writer" && (declaredMethod prog t m).isNone then
        env.writerCall p (.struct s) m args else
      if s == "Error" && m == "get_stack_trace" then .call "$stackTrace" (.place p :: values) else
      let cs := throughValue (viewCallees prog views s m)
      let static := fun g => cs.any fun c => c.cand.static && c.cand.name == (g.takeWhile (· != '*')).toString
      let found := fun e => if foundFreely p then e else .call throughValueCall [.place p, e]
      let held := if cs.isEmpty then fieldFormals prog (.struct s) m else []
      if plain && !marked cs && !bindsValue held args.length && !cs.any (·.cand.static) then .method p m args else
      if plain && !marked cs && cs.length == 1 && held.isEmpty then found (.call (methodCallee s m) args) else
      if !held.isEmpty then
        match bindArgs (held.map (·.2)) names with
        | .ok filled => let (g, vs) := boundTo prog env m (held.zip filled) values
          .method p g vs
        | .error why => .method p (misboundCallee why) values
      else if cs.isEmpty then .method p m values
      else
      match bindTo prog env cs names values known (some (env.resArg prog recv t)) with
      | .call g vs => match calleeTurns g with
        | (ts, g) => if static g then found (.call (boundCallee (turnedCallee ts (methodCallee s g))) vs) else
        match ts with
        | [] => .method p (boundCallee g) vs
        | ts =>
          let recv := match p with | .transferred q => Expr.transfer q | p => .place p
          .call (boundCallee (turnedCallee (turnsAfter 1 ts) (methodCallee s g))) (recv :: vs)
      | .misbound why => .method p (misboundCallee why) values
      | .noneFit => .method p (noMatchName m) values
      | .ambiguous => .method p (ambiguousName m) values
    | some t =>
      if isPointer t && m == "unsafe_write" && (names == [some "copy"] || names == [some "init_with"]) then
        .method p (if names == [some "copy"] then "$writeCopy" else "$writeMade") values else
      let short := args.isEmpty && (t matches .int | .num _ | .bool) && !(libraryMethod t m).isEmpty
      if plain && !short then (if textTy t then env.writerCall p t m args else .method p m args) else
      if lacksMember t m then .method p m values else
        let bound := if m == "split" && (textTy t || viewsText t) then (bindSplit names values).map fun (g, vs) => (g, vs, [])
          else env.library? prog (libraryMethod t m) m names values
        bound.elim (.method p m args) fun (g, vs, turns) => inTextOrder turns (.method p g vs)
    | none => .method p m values

/-- The call `c(args)` of a value of a struct with a `__call__`, whose own calls are
bound: that of the method with `c` as its receiver, if a name or a default value binds
its arguments. Any other call of a value is as `bindValueCall` gives it. -/
def bindReceiver (prog : Program) (env : TyEnv) (c : Expr) (args : List Expr) : Expr :=
  let t? := (inferExpr prog env .unknown c).2
  match t?, declaredMethod prog t? "__call__" with
  | some t@(.struct s), some (_, fd) =>
    let receiver : Name := "$called"
    match bindMethod prog (env.push receiver t) (.var receiver) "__call__" args with
    | .method _ "__call__" vs =>
      let formals := (formalParams prog (s ++ ".__call__") fd.params).drop 1
      if !bindsValue formals vs.length then .callValue .unknown c vs else
      match bindArgs (formals.map (·.2)) (vs.map fun _ => none) with
      | .ok filled =>
        let (g, vs) := boundTo prog env "__call__" (formals.zip filled) vs
        let (ts, g) := calleeTurns g
        .call (boundCallee (turnedCallee (turnsAfter 1 ts) (methodCallee s g))) (c :: vs)
      | .error _ => .callValue .unknown c vs
    | .method _ m vs => .call (match boundName? m with
      | some g => boundCallee (methodCallee s g)
      | none => if m.startsWith "$" then m else methodCallee s m) (c :: vs)
    | .call g (_ :: vs) => .call g (c :: vs)
    | _ => .callValue .unknown c args
  | _, _ => bindValueCall prog env c args

/-- The call of `f` with the arguments `args`, whose own calls are bound. A
callee that nothing declares takes the values alone, and the checker
reports it. A function of the standard library keeps the keywords, which
are outside the subset. -/
def bindCall (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) : Expr :=
  let f := pathCallee prog env f args
  let (names, values) := (args.map splitKeyword).unzip
  if let some e := pointerCreation? f ((env.lookup f).isSome || !(builtinName prog f || prog.imported.contains f)) args then e else
  if let some e := (ownerCreation? prog f args).filter fun _ => (env.lookup f).isNone then e else
  let known := Thunk.mk fun _ => values.map (env.knownArg prog)
  let plain := names.all (·.isNone)
  let single (ps : List (Param × Formal)) :=
    if plain && !bindsValue ps args.length then Expr.call f args else
    match bindArgs (ps.map (·.2)) names with
    | .ok filled =>
      let (g, vs) := boundTo prog env f (ps.zip filled) values
      .call (boundCallee g) vs
    | .error why => .call (misboundCallee why) values
  if f == templateCall then env.templateValue args else
  if (boundName? f).isSome || f.startsWith "$" then .call f args else
  if isVectorName f && !plain then
    .call (if names == [some "fill"] then fillCallee f else noMatchName (methodCallee f "__init__")) values else
  match env.lookup f with
  | some (.fn ps _ _) => single (valueFormals ps)
  | some t => match declaredMethod prog (some t) "__call__" with
    | some (s, fd) =>
      if fd.params.any (isPack ·.name) || ((prog.markers.lookup (s ++ ".__call__")).bind (·.keywords)).isSome then bindMethod prog env (.var f) "__call__" args else
        single ((formalParams prog (s ++ ".__call__") fd.params).drop 1)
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
        | [some x], [e] => (env.copyOrMove prog (some (.struct sd.name)) x e).getD failed
        | _, _ => failed
    | none =>
      let cs := funCallees prog f
      if cs.isEmpty then
        if !builtinName prog f && !(importedFunctions.contains f && prog.imported.contains f) then .call f values else
        if plain && !namesArguments f then (env.templateWriter f args).getD (.call f args) else
        if f == "print" && names.contains (some keywordsMark) then .call (misboundCallee .extra) values else
        if f == "print" && names.contains (some "file") then (printToFile prog env names values).getD (.call f args) else
        let copied := match names, values with
          | [some x], [e] => env.libraryCopy prog none f x e
          | _, _ => none
        let text := (bindText f names values).map fun (g, vs) => (g, vs, ([] : List Nat))
        match copied, text <|> env.library? prog (libraryFunction f) f names values with
        | some e, _ => e
        | none, some (g, vs, turns) => (env.templateWriter g vs).getD (inTextOrder turns (.call g vs))
        | none, none => .call f args
      else if plain && !marked cs then .call f args else
      match bindTo prog env cs names values known with
      | .call g vs => .call (boundCallee g) vs
      | .misbound why => .call (misboundCallee why) values
      | .noneFit => .call (noMatchName f) values
      | .ambiguous => .call (ambiguousName f) values

end MojoGrimoire.Parse
