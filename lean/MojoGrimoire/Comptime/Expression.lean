import MojoGrimoire.Comptime.Lambdas

/-!
The expressions of a program with every name of compile-time code replaced by
what it stands for.

A use of a constant makes a value of it where it stands. Only a value of a
type that is copied implicitly is made so: any other needs
`materialize[N]()`, or is used at compile time, `comptime (len(N))`
(`tests/sweep/comptime/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The expression that a use of `m`, named `x`, is in the scope `sc`. -/
def use (sc : Scope) (x : Name) (m : Meaning) : M Expr := do
  match m with
  | .value e t =>
    if sc.static || madeImplicitly (← get).out t then pure e
    else erroneous sc (.notMaterializable t)
  | .type _ | .traits _ => erroneous sc (.valueAsType x)
  | .family g => erroneous sc (.arityMismatch g 0 0)
  | .later k .. => outside s!"the constant `{k}`"
  | .dynamic => if sc.static then erroneous sc (dynamicError x) else pure (.place (.var x))
  | .held p => if sc.static then erroneous sc (dynamicError x) else pure (.place p)
  | .uncaptured => erroneous sc (.notCaptured x)
  | .nested g => outside s!"the function `{g}`"

/-- The place that holds the value `e` of a constant while an operation uses
it. -/
def heldPlaceOf (e : Expr) : M Place := do
  let n := (← get).fresh
  modify fun st => { st with fresh := n + 1 }
  pure (.deref s!"$ref{100000 + n}" e)

/-- The index `i'` of `q`, which stands for the index `i` as written. An element
of a tuple is told by a literal. In the pass that computes nothing, the first
one stands for an unknown one if all have the same type. -/
def indexOf (sc : Scope) (i : Expr) (q : Place) (i' : Expr) : M Expr := do
  if i == i' then return i'
  let some t ← typeOf sc (.place q) | return i'
  let .fn ps r _ := writtenTy t | return i'
  if appliedGeneric? r != some "Tuple" then return i'
  match (plainNorm i').int?, ps.toList.map (·.2.2) with
  | some n, _ => pure (.int n)
  | none, t :: ts => if ts.all (· == t) then pure (.int 0) else pure i'
  | none, [] => pure i'

/-- One step of the reading of a place. -/
def placeStep (r : Reader) (sc : Scope) (p : Place) : M Place := do
  match ← r.known sc p with
  | some .dynamic => if sc.static then heldPlaceOf (← use sc (placeRoot p) .dynamic) else pure p
  | some (.value (.place q) _) => pure q
  | some (.held q) => if sc.static then heldPlaceOf (← use sc (placeRoot p) (.held q)) else pure q
  | some m@(.value ..) => heldPlaceOf (← use sc "" m)
  | some (.type (.struct s)) => pure (.var s)
  | some (.type t) => pure (.var (Print.tyText t))
  | some m => heldPlaceOf (← use sc (placeRoot p) m)
  | none => match p with
    | .var x => pure (.var x)
    | .field q k => pure (.field (← r.place sc q) k)
    | .index q i => do
      if (← r.known sc q) matches some (.type _) then
        return ← heldPlaceOf (← erroneous sc (.arityMismatch (placeRoot q) 0 1))
      pure (.index (← r.place sc q) (← indexOf sc i (← r.place sc q) (← r.expr sc i)))
    | .transferred q => pure (.transferred (← r.place sc q))
    | .deref k e => do
      let e ← r.expr sc e
      -- A loop of compile time repeats its body, and each copy has a place of its own.
      if sc.static || (← get).checking then pure (.deref k e) else heldPlaceOf e

/-- Whether an expression of compile-time code is a type or a trait. -/
def typeOrTraits? (r : Reader) (sc : Scope) (e : Expr) : M (Option Meaning) := do
  let known (p : Place) := do
    match ← r.known sc p with
    | some m@(.type _) | some m@(.traits _) => pure (some m)
    | some _ => pure none
    | none => match p with
      | .var x => pure <| (preludeType? x).map .type <|>
          if preludeTraits.contains x then some (.traits [x]) else none
      | .index (.var "List") (.list t []) => some <$> .type <$> r.ty sc t
      | _ => pure none
  match e with
  | .place p => known p
  | .call "$type" [.list t []] => some <$> .type <$> r.ty sc t
  | _ => pure none

/-- `conforms_to(t, K)` for the traits `ks`, joined by `&`. For a type parameter
whose bounds do not give the trait it is not known. -/
def conforms (t : Ty) (ks : List Name) : M Expr := do
  let parts ← ks.mapM fun k => do
    let st ← get
    let a := match t with
      | .struct a => if isArchetype st.out a then a else ""
      | _ => ""
    if a.isEmpty || (conformsTo st.out t k && !st.widened.contains (a, k)) then return .bool (conformsTo st.out t k)
    let key := s!"conforms_to({a}, {k})"
    unless st.conforms.any (·.1 == key) do set { st with conforms := (key, a, k) :: st.conforms }
    symbolFor (.other key) .bool
  match parts with
  | [] => pure (.bool true)
  | p :: ps => pure (ps.foldl (.binary .and) p)

/-- The declarations that a call of `g` may run, as `withLambdas` takes them. -/
def calleesOf (g : Name) : M (List (Name × List Param × CtSig)) := do
  let source := (← get).source
  match ← sourceStruct? g with
  | some sd => pure ((initParams sd).map fun (key, ps) => (key, ps, (signature? source g).getD {}))
  | none => do
    pure ((← candidates g).zipIdx.map fun ((_, fd, sig), k) => (overloadName g k, fd.params, sig))

/-- The methods named `m` that a call may run, as `withLambdas` takes them. -/
def methodsOf (m : Name) : M (List (Name × List Param × CtSig)) := do
  let source := (← get).source
  pure <| source.structs.flatMap fun sd =>
    ((sd.methods.filter (·.name == m)).zipIdx.map fun (fd, k) =>
      let own := (signature? source (signatureKey (some sd.name) m k)).getD {}
      let all := { own with params := own.params ++ ((signature? source sd.name).getD {}).params }
      (sd.name ++ "." ++ overloadName m k, if sd.statics.contains m then fd.params else fd.params.drop 1, all))

/-- Reads the clause `for` of a comprehension that binds `bound` to each element
of `source`: what follows, `rest`, stands in the loop that the clause is. No
comprehension runs at compile time. -/
def clauseStep (r : Reader) (sc : Scope) (f : Name) (bound source rest : Expr) : M Expr := do
  if sc.static then outside "a comprehension in compile-time code"
  let source ← r.expr sc source
  let (x, parts) := loopTarget ((loopBinding? f).getD .plain) bound
  let names := clauseNames f bound
  let inner := { sc with
    wrap := fun ss => sc.wrap [.whileLoop (.call f [source]) (.decl x .unknown none :: parts ++ ss)]
    names := names.map (·, .dynamic) ++ sc.names }
  let before := (← get).kept
  modify fun st => { st with kept := [] }
  let rest ← r.expr inner rest
  -- A variable of the clause ends with its loop.
  modify fun st => { st with kept := before ++ st.kept.filter fun (_, p) => !names.contains (rootOf p) }
  pure (.call f [bound, source, rest])

/-- One step of the reading of a call of the name `f`. -/
def callStep (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M Expr := do
  if f == ctValueCall then
    let [e] := args | outside "`comptime` with no value"
    return ← use sc "" (← r.meaning { sc with static := true } .unknown e)
  if f == "conforms_to" then
    if let [a, b] := args then
      if let (.type t, .traits ks) := (← r.meaning sc .unknown a, ← r.meaning sc .unknown b) then
        return ← conforms t ks
  if (loopBinding? f).isSome then
    if let [bound, source, rest] := args then return ← clauseStep r sc f bound source rest
  let f := sc.real f
  let called := match bracketed? (.var f) with
    | some (g, _) => sc.real g
    | none => f
  let args ← withLambdas (calleesOf called) args
  let args' := args.mapM (r.expr sc)
  if f.startsWith "$" then return .call f (← args')
  match sc.names.lookup f with
  | some .dynamic =>
    if sc.static then return ← erroneous sc (dynamicError f)
    return ← callValueAt r sc (.var f) [] args
  | some (.held p) =>
    if sc.static then return ← erroneous sc (dynamicError f)
    return ← callValueAt r sc p [] args
  | some .uncaptured => return ← use sc f .uncaptured
  | _ => pure ()
  let open_ (g : Name) (brackets : List BracketArg) : M (Option Expr) := do
    if (sc.names.lookup g).isSome then return none
    let p := (← get).source
    if p.structs.any (·.name == g) then
      if (signature? p g).isNone then return none
      let args ← args'
      return some (← (markIn? args).elim (constructOpen r sc g brackets args) pure)
    let cs ← candidates g
    if cs.isEmpty || cs.all fun (_, _, sig) => sig == {} then return none
    let args ← args'
    return some (← (markIn? args).elim (callOpen r sc g brackets args) pure)
  match bracketed? (.var f) with
  | some (g, brackets) =>
    if g == "materialize" then
      if let [(none, e)] := brackets then
        if let .value e _ ← r.meaning { sc with static := true } .unknown e then return e
    let g := sc.real g
    match sc.names.lookup g with
    | some .dynamic => if ← isOpenClosure sc (.var g) then return ← callValueAt r sc (.var g) brackets args
    | some (.held p) => if ← isOpenClosure sc p then return ← callValueAt r sc p brackets args
    | _ => pure ()
    if let some e ← open_ g brackets then return e
    if (sc.names.lookup g).isNone && !(← candidates g).isEmpty then
      return ← erroneous sc (.arityMismatch g 0 brackets.length)
  | none => if let some e ← open_ f [] then return e
  match ← r.known sc (.var f) with
  | some (.type t) => do
    let args ← args'
    let more ← match t with
      | .struct x => hiddenArgs (x ++ ".__init__")
      | _ => pure []
    pure (construct t (args ++ more))
  | some (.value (.place (.var g)) _) => do
    requestPlain r g
    let args ← args'
    pure (.call g (args ++ (← hiddenArgs g)))
  | some (.value e (.fn ..)) => pure (.callValue .unknown e (← args'))
  | some m => do let _ ← args'; use sc f m
  | none => pure (.call f (← args'))

/-- Calls the static method `m` of the struct `s`, whose own parameters the
arguments `args` give: `Box.make(4)`. -/
def staticOpen (r : Reader) (sc : Scope) (s m : Name) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  let sig := (signature? (← get).source s).getD {}
  let one (fd : FunDecl) : M Expr := do
    let i := sd.methods.findIdx (· == fd)
    let key := s ++ "." ++ overloadName m ((sd.methods.take i).countP (·.name == m))
    let given ← match filledBy (← get).source key fd.params args with
      | .ok given => pure given
      | .error why => reject sc (misfit m fd.params.length args.length why)
    let params ← bindParams r sc s sig [] [] (inferFrom sc given)
    let x ← requestStruct r s params
    let m' ← methodOpen r sc x m brackets args
    callMethod r (some x) m
    pure (.method (.var x) m' args)
  firstOf (reject sc (.unknownAttribute s m)) one (sd.methods.filter (·.name == m))

/-- Whether `t` is the type of a closure. -/
def isClosure (t : Ty) : M Bool := do
  let st ← get
  pure (match t with
    | .struct s => (st.closures.lookup s).isSome
    | _ => false)

/-- Calls the value of the expression `c`, which is no place of the program, with
`args`: a function that a `lambda` made, a closure, or a value of a function
type. -/
def callResult (sc : Scope) (t : Ty) (c : Expr) (args : List Expr) : M Expr := do
  match c with
  | .place (.var g) =>
    if (findFun (← get).out g).isSome then return .call g (args ++ (← hiddenArgs g))
  | _ => pure ()
  let args ← ownArgs sc (typeOf sc c) args
  if (← get).closures.isEmpty then return .callValue t c args
  match ← typeOf sc c with
  | some (.struct s) =>
    if ← isClosure (.struct s) then
      let q ← match c with
        | .place q => pure q
        | c => heldPlaceOf c
      return .method q "__call__" (args ++ (← hiddenArgs (s ++ ".__call__")))
  | _ => pure ()
  pure (.callValue t c args)

/-- Whether the struct `s` of the program has a field `m` that is a closure. -/
def closureField? (s m : Name) : M Bool := do
  match (findStruct (← get).out s).bind (·.fields.lookup m) with
  | some t => isClosure t
  | none => pure false

/-- Reads a call of the method `m` of `p` with `brackets` after its name. A
member of a type that is a type itself creates a value: `Self.T()`. -/
def methodCall (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets : List BracketArg)
    (args : List Expr) : M Expr := do
  let args ← (← withLambdas (methodsOf m) args).mapM (r.expr sc)
  let source := (← get).source
  let generic := source.structs.any fun sd =>
    (signature? source (sd.name ++ "." ++ m)).isSome || (signature? source (sd.name ++ "." ++ m ++ "#1")).isSome
  let finish (x : Name) (q : Place) : M Expr := do
    let m' ← if generic then methodOpen r sc x m brackets args else pure m
    callMethod r (if x.isEmpty then none else some x) m
    let more ← hiddenArgs (x ++ "." ++ m')
    if more.isEmpty then keep sc q
    pure (.method q m' (args ++ more))
  match ← r.known sc p with
  | some (.family s) => staticOpen r sc s m brackets args
  | some (.type t) =>
    match (← memberOf t m), t with
    | some k, _ => match ← force r sc k with
      | .type u => pure (construct u args)
      | .value (.place (.var g)) _ => pure (.call g args)
      | k => use sc m k
    | none, .struct x => finish x (.var x)
    | none, t => pure (.method (.var (Print.tyText t)) m args)
  | _ =>
    let q ← r.place sc p
    if !(← get).closures.isEmpty then
      match ← typeOf sc (.place q) with
      | some (.struct x) =>
        if (← closureField? x m) then return ← callValueAt r sc (.field q m) brackets args
      | _ => pure ()
    if sc.callsByBound then
      let some (.struct x) ← typeOf sc (.place q) | pure ()
      if (((findStruct (← get).out x).bind (·.fields.lookup m)).any fun t => t matches .struct _) then
        return ← callValueAt r sc (.field q m) brackets args
    -- The type of `q` matters where several methods have the name.
    let structs := ((← get).uncalled.filter (·.2.1 == m)).map (·.1)
    if !generic && structs.eraseDups.length < 2 && (← get).refs.isEmpty then finish "" q else
    match ← typeOf sc (.place q) with
    | some (.struct x) => finish x q
    | _ => finish "" q

/-- One step of the reading of a call of the method `m` of `p`. -/
def methodStep (r : Reader) (sc : Scope) (p : Place) (m : Name) (args : List Expr) : M Expr :=
  match bracketed? (.var m) with
  | some (m, brackets) => methodCall r sc p m brackets args
  | none => methodCall r sc p m [] args

/-- Whether some method of the program named `m` has parameters in brackets.
-/
def isOpenMethod (m : Name) : M Bool := do
  let p := (← get).source
  let ends (key : Name) := ((key.splitOn "#").headD "").endsWith ("." ++ m)
  pure (p.signatures.any (ends ·.1) || p.generics.any (ends ·.1))

/-- `t == u` for two types, or `t != u` when `equal` does not hold. For a type
parameter it is not known, unless both are the same. -/
def sameType (t u : Ty) (equal : Bool) : M Expr := do
  let st ← get
  let unknown (t : Ty) : Bool := (Ty.structNames t).any (isArchetype st.out)
  if t == u || !(unknown t || unknown u) then return .bool ((t == u) == equal)
  let (a, b) := (Print.tyText t, Print.tyText u)
  let e ← symbolFor (.other (if a ≤ b then s!"{a} is {b}" else s!"{b} is {a}")) .bool
  pure (if equal then e else .unary .not e)

/-- One step of the reading of an expression. -/
def exprStep (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  match e with
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => pure e
  | .place p =>
    match ← r.known sc p with
    | some m =>
      let e ← use sc (placeRoot p) m
      if let .place q := e then if m.isVariable then keep sc q
      pure e
    | none =>
      let q ← r.place sc p
      keep sc q
      pure (.place q)
  | .transfer p =>
    match ← r.known sc p with
    | some .dynamic | some (.held _) | none =>
      let q ← r.place sc p
      if (← holdHere sc q) == .changing && (← isReferred q) then
        if let some t ← typeOf sc (.place q) then
          if !isTrivial (← get).out t then addMove sc q
      keep sc q
      pure (.transfer q)
    | some .uncaptured => use sc (placeRoot p) .uncaptured
    | some (.value (.place (.var _)) .unknown) => erroneous sc (.transferFromElement p)
    | some _ => erroneous sc (.transferFromConstant p)
  | .copy p => do
    let q ← r.place sc p
    let st ← get
    if st.closures.isEmpty && !st.out.structs.any (isFunctionTrait ·.name) then return .copy q
    match ← typeOf sc (.place q) with
    | some (.fn ..) => pure (.place q)
    | some t => do
      if (← get).checking && (← isClosure t) then return ← erroneous sc (.notCopyable t)
      keep sc q
      pure (.copy q)
    | none => pure (.copy q)
  | .call "$lambda" es => lambdaStep r sc es
  | .call f args => callStep r sc f args
  | .method p m args => methodStep r sc p m args
  | .unary op a => .unary op <$> r.expr sc a
  | .binary op a b =>
    if op == .eq || op == .ne then
      if let some (.type t) ← typeOrTraits? r sc a then
        if let some (.type u) ← typeOrTraits? r sc b then return ← sameType t u (op == .eq)
    pure (.binary op (← r.expr sc a) (← r.expr sc b))
  | .list t es => pure (.list (← r.ty sc t) (← es.mapM (r.expr sc)))
  | .listInit t es => pure (.listInit (← r.ty sc t) (← es.mapM (r.expr sc)))
  | .callValue t c args =>
    if let .place (.index (.field q m) i) := c then
      if ← isOpenMethod m then return ← methodCall r sc q m [(none, i)] args
      let structs := (← get).source.structs
      if structs.any (fun sd => sd.methods.any (·.name == m)) && !structs.any (fun sd => (sd.fields.lookup m).isSome) then
        return ← erroneous sc (.arityMismatch m 0 1)
    if let .place (.field q m) := c then return ← methodStep r sc q m args
    if let .place (.var g) := c then return ← callStep r sc g args
    if let .place p := c then
      if let some (g, brackets) := bracketed? p then
        let g := sc.real g
        match sc.names.lookup g with
        | some .dynamic => if ← isOpenClosure sc (.var g) then return ← callValueAt r sc (.var g) brackets args
        | some (.held p) => if ← isOpenClosure sc p then return ← callValueAt r sc p brackets args
        | _ => pure ()
        if (sc.names.lookup g).isNone then
          if g == "materialize" then
            if let [(none, e)] := brackets then
              if let .value e _ ← r.meaning { sc with static := true } .unknown e then return e
          let p := (← get).source
          if p.structs.any (·.name == g) && (signature? p g).isSome then
            let args ← args.mapM (r.expr sc)
            return ← (markIn? args).elim (constructOpen r sc g brackets args) pure
          if (← candidates g).any fun (_, _, sig) => sig != {} then
            let args ← args.mapM (r.expr sc)
            return ← (markIn? args).elim (callOpen r sc g brackets args) pure
      match ← r.known sc p with
      | some (.type t) => return construct t (← args.mapM (r.expr sc))
      | some (.value (.place (.var g)) _) => return .call g (← args.mapM (r.expr sc))
      | _ => pure ()
    let c ← r.expr sc c
    let args ← args.mapM (r.expr sc)
    callResult sc (← r.ty sc t) c args
  | .withDrops .. | .temp .. => pure e

end MojoGrimoire.Comptime
