import MojoGrimoire.Comptime.Apply
import MojoGrimoire.Comptime.Choice
import MojoGrimoire.Comptime.Inferred
import MojoGrimoire.Comptime.LambdaTypes
import MojoGrimoire.Comptime.OpenValues

/-!
The types that a `lambda` takes as an argument of a call (#937, #2504): those of the function type
that the parameter has, or that bounds its type parameter. What the brackets and the other
arguments tell of the parameters that this type names comes first
(`tests/sweep/lambda-forms/README.md`, point 7).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A declaration that a call may run: its name in `Program.defaults`, the one under which the
names around it are kept, its parameters and those in brackets, and those of these that are known. -/
structure LambdaCallee where
  key : Name
  owner : Name
  params : List Param
  sig : CtSig := {}
  known : List (Name × Meaning) := []

/-- The parameters in brackets of `c` that are known in a call with the arguments that fill its
parameters as `filled` says: those that the brackets give, and what the arguments tell but for each
`lambda` that leaves out types. -/
def toldBy (r : Reader) (sc : Scope) (c : LambdaCallee) (filled : List (Ty × Expr)) : M (List (Name × Meaning)) := do
  let own : Scope := { names := c.known ++ (← envOf c.owner).names, within := declScope c.owner, static := true }
  let left := (c.sig.params.map (·.name)).filter fun x => (c.known.lookup x).isNone
  if left.isEmpty then return c.known
  let tell : M (List (Name × Meaning)) := do
    let others ← (filled.filter fun (_, e) => !leavesTypes e).mapM fun (t, e) => do pure (t, ← r.expr sc e)
    pure ((← inferFrom r sc own others { names := left }).got ++ c.known)
  -- What this reads is read again with the call, and its errors are those of the call.
  match tell.run (← get) with
  | .ok (known, _) => pure known
  | .error _ => pure c.known

/-- The type that the call of `c` with the arguments that fill its parameters as `filled` says
expects where the parameter has the type `t`, and the parameters in brackets of it that nothing
tells. -/
def expectedLambda (r : Reader) (sc : Scope) (c : LambdaCallee) (filled : List (Ty × Expr)) (t : Ty) :
    M (Ty × List Name) := do
  let t := (boundType (← get).source c.sig t).getD t
  let open_ := (c.sig.params.map (·.name)).filter fun x => Print.tyText t |> mentions x
  if open_.isEmpty && c.known.isEmpty then return (t, [])
  let known ← toldBy r sc c filled
  let unknown := open_.filter fun x => (known.lookup x).isNone
  if !unknown.isEmpty then return (t, unknown)
  let own : Scope := { names := known ++ (← envOf c.owner).names, within := declScope c.owner, static := true }
  match (r.ty own t).run (← get) with
  | .ok (t, _) => pure (t, [])
  | .error _ => pure (t, open_)

/-- Whether a function type stands behind the name of a constant as the type `t` of a parameter, or
as the only bound of it: that gives a `lambda` no types. -/
def behindName (p : Program) (sig : CtSig) (t : Ty) : Bool :=
  let isNamed (k : Name) : Bool := (functionConstant? p k).isSome ||
    ((traitsIn p 100 (.place (.var k))).getD []).any isFunctionTrait
  match t with
  | .struct x => match someBounds? x with
    | some ks => ks.any isNamed
    | none => (functionConstant? p x).isSome || (sig.params.find? (·.name == paramName x)).any (·.bounds.any isNamed)
  | _ => false

/-- The function type with parameters in brackets that bounds the type `t` of a parameter of `c`, if
one does, in the call that `toldBy` describes. -/
def openBound? (r : Reader) (sc : Scope) (c : LambdaCallee) (filled : List (Ty × Expr)) (t : Ty) : M (Option Name) := do
  let .struct x := t | return none
  let some q := c.sig.params.find? (·.name == paramName x) | return none
  if !q.bounds.any fun k => isOpenFunction k || !preludeTraits.contains k then return none
  let own : Scope := { names := (← toldBy r sc c filled) ++ (← envOf c.owner).names, within := declScope c.owner, static := true }
  let ks ← boundsOf r own q
  let st ← get
  pure (ks.find? fun k => (st.openTypes.lookup k).isSome)

/-- A declaration that a call may run, with the arguments that fill its parameters, each with its place in the
call (`filledAt`), and the arguments with the types that its parameters give each `lambda`. -/
structure Typed where
  callee : LambdaCallee
  filled : List (Nat × Ty × Expr)
  args : List Expr

/-- The one of `all` that a call with the arguments `args` runs. A `lambda` that leaves out types tells nothing of that:
the other arguments choose, as they do among overloads, and where they fit several that give it other types, the
call is ambiguous. -/
def chosenTyped (r : Reader) (sc : Scope) (all : List Typed) (args : List Expr) : M (Option Typed) := do
  if all.length < 2 then return all.head?
  let tells (i : Nat) : Bool := (args[i]?).any fun a => !leavesTypes (splitKeyword a).2 && all.all fun c => c.args[i]? == some a
  let others ← ((args.zipIdx.filter (tells ·.2)).map fun (a, i) => (i, (splitKeyword a).2)).mapM fun (i, e) => return (i, ← r.expr sc e)
  let rivals : List Rival := all.zipIdx.map fun (c, index) =>
    { index, key := "", sig := c.callee.sig
      params := others.zipIdx.map fun ((i, _), k) => ⟨.read, s!"a{k}", ((c.filled.lookup i).map (·.1)).getD .unknown⟩ }
  let bind (c : Rival) : M (List (Name × Meaning)) := do
    let some c := all[c.index]? | return []
    return (← toldBy r sc c.callee (c.filled.map (·.2))) ++ (← envOf c.callee.owner).names
  let g := ((all.head?).map (·.callee.owner)).getD ""
  let chosen ← match (chooseRival r sc g rivals [] (others.map (·.2)) bind).run (← get) with
    | .ok (c, _) => pure c
    | .error _ => pure (.error g)
  let types (c : Typed) : List (List Ty) := c.args.map fun a => ((splitKeyword a).2.lambda?.map fun (h, _) => h.result :: h.params.map (·.ty)).getD []
  match chosen with
  | .ok c => return all[c.index]?
  | .error x =>
    if isAmbiguousName x && all.any fun c => all.any (types · != types c) then reject sc (.ambiguousCall g)
    return all.head?

/-- The arguments `args` of a call of one of `callees` in the scope `sc`, where each `lambda` has the
types that the parameter that it is for gives it, and a function with parameters in brackets
(#2504) is a value of the function type that bounds that one. -/
def withLambdas (r : Reader) (sc : Scope) (callees : M (List LambdaCallee)) (args : List Expr) : M (List Expr) := do
  let st ← get
  let named := st.opens && args.any fun a => let e := (splitKeyword a).2; e matches .place _ || e.lambda?.isSome
  if !named && !args.any fun a => leavesTypes (splitKeyword a).2 then return args
  let source := st.source
  let callees ← callees
  let isInit (c : LambdaCallee) : Bool := c.owner != "" && (c.key == "" || c.key.startsWith (c.owner ++ ".__init__"))
  let fitting := callees.filterMap fun c => (filledAt source c.key c.params args).toOption.map (c, ·)
  let typed (c : LambdaCallee) (filled : List (Nat × Ty × Expr)) : M (List Expr) := args.zipIdx.mapM fun (a, i) => do
    let (x, e) := splitKeyword a
    let given := filled.map (·.2)
    let some (t, _) := filled.lookup i | return a
    if named && e matches .place _ then
      let some k ← openBound? r sc c given t | do
        -- Another declaration of the name may take a function with parameters in brackets.
        if fitting.length > 1 && (boundType source c.sig t).isSome then
          if let some (.family g ..) ← openNamed? r sc e then
            if (signature? source g).any (!·.params.isEmpty) then reject sc (.typeMismatch t .unknown)
        return a
      return (← openArgument? r sc e k).elim a fun e => x.elim e (keywordArg · e)
    if let some (h, _) := e.lambda? then if st.opens then if let some k ← openBound? r sc c given t then
      -- Its brackets hold as many parameters as those that the type writes.
      let written := ((← get).openTypes.lookup k).elim 0 fun (sig, _) => sig.params.countP (!isOpened ·.name)
      if h.brackets.length != written then reject sc (.typeMismatch t .unknown)
    if !leavesTypes e then return a
    if st.opens then if let some k ← openBound? r sc c given t then
      let names := (((← get).openTypes.lookup k).map (·.2.2.2)).getD []
      let e := withOpenTypes (writtenOpen k) e names
      if leavesTypes e then
        let count := (signature? (← get).source (k ++ ".__call__")).elim 0 (·.params.length)
        reject sc (if e.lambda?.any (·.1.brackets.length == count) then .invalidType .unknown else .typeMismatch t .unknown)
      return x.elim e (keywordArg · e)
    let (want, unknown) ← expectedLambda r sc c given t
    let e := withTypes want e unknown
    if leavesTypes e && (e.lambda?.isSome || behindName source c.sig t || isInit c) then
      reject sc (if isInit c then .noMatchingInit (.struct c.owner) else .typeMismatch t .unknown)
    pure (x.elim e (keywordArg · e))
  let some (c, given) := fitting.head? | do
    if let some c := callees.head? then if callees.all isInit && args.any fun a => leavesTypes (splitKeyword a).2 then
      reject sc (.noMatchingInit (.struct c.owner))
    return args
  if fitting.length == 1 then return ← typed c given
  let taken ← fitting.filterMapM fun (c, given) => do
    let .ok (args, _) := (typed c given).run (← get) | return none
    return some { callee := c, filled := given, args : Typed }
  let untyped := args.any fun a => leavesTypes (splitKeyword a).2
  if let some c ← if untyped then chosenTyped r sc taken args else pure taken.head? then
    return ← typed c.callee c.filled
  -- No declaration takes the `lambda`.
  if args.any fun a => (splitKeyword a).2.lambda?.isSome then reject sc (.noMatchingInit (.struct c.owner))
  typed c given

/-- The parameters of the function types `ts`, as `withLambdas` takes them. -/
def typeCallees (ts : List Ty) : List LambdaCallee :=
  ts.filterMap fun t => match t with
    | .fn ps .. => some { key := "", owner := "", params := ps.toList.zipIdx.map fun ((x, c, t), i) =>
        let f := typeFormal x
        (⟨c, if f.name == "" then s!"a{i}" else f.name, t⟩ : Param) }
    | _ => none

/-- The declarations that a call of `g` with `brackets` after its name may run in the scope `sc`, as
`withLambdas` takes them. -/
def calleesOf (r : Reader) (sc : Scope) (g : Name) (brackets : List BracketArg := []) : M (List LambdaCallee) := do
  let st ← get
  let source := st.source
  let known (sig : CtSig) : List (Name × Meaning) :=
    if brackets.isEmpty then [] else match (givenValues r sc g sig [] brackets ([], [])).run st with
      | .ok (values, _) => values
      | .error _ => []
  if let some .dynamic := sc.names.lookup g then
    return typeCallees (((← typeOf sc (.place (.var g))).map (callTypes st)).getD [])
  match ← sourceStruct? g with
  | some sd =>
    let outer := (signature? source g).getD {}
    pure ((initParams sd).map fun (key, ps) =>
      let own := if key == "" then {} else (signatureOf source key).getD {}
      { key, owner := g, params := ps, sig := { own with params := own.params ++ outer.params }, known := known outer })
  | none => do
    if let ("Optional", [(_, e)], none) := (g, brackets, sc.names.lookup g) then
      return (writtenType? e).toList.map fun t => { key := "", owner := "", params := [⟨.owned, "value", t⟩] }
    pure ((← candidates g).zipIdx.map fun ((_, fd, sig), k) =>
      { key := overloadName g k, owner := g, params := fd.params, sig, known := known sig })

/-- The declarations that a call of `m`, whose name has brackets or a constant for them, with `brackets`
may run, as `withLambdas` takes them. -/
def familyCallees (r : Reader) (sc : Scope) (m : Meaning) (brackets : List BracketArg) : M (List LambdaCallee) := do
  let .family g given _ := m | return []
  pure ((← calleesOf r sc g brackets).map fun c => { c with known := c.known ++ given })

/-- The declarations that a call of the constant or the parameter in brackets `m` may run, as
`withLambdas` takes them: a function that it names, or one of its type. -/
def constantCallees (r : Reader) (sc : Scope) (m : Option Meaning) : M (List LambdaCallee) := do
  match m with
  | some m@(.family ..) => familyCallees r sc m []
  | some (.value e t) => do
    let named ← match e with
      | .place (.var f) => calleesOf r { sc with names := [] } f
      | _ => pure []
    pure (if named.isEmpty then typeCallees [t] else named)
  | _ => pure []

/-- The declarations that a call of the name `g` with `brackets` may run, as `withLambdas` takes them,
also where a constant names the function or is a `lambda`. -/
def namedCallees (r : Reader) (sc : Scope) (g : Name) (brackets : List BracketArg) : M (List LambdaCallee) := do
  if let some m@(.family ..) := sc.names.lookup g then return ← familyCallees r sc m brackets
  let callees ← calleesOf r sc g brackets
  if !callees.isEmpty || !brackets.isEmpty || (sc.names.lookup g).any (·.isVariable) then return callees
  constantCallees r sc (← r.known { sc with static := true } (.var g))

/-- The method `__call__` of the type `t`, when it has parameters in brackets, as `withLambdas` takes it. -/
def openCallees (t : Option Ty) : M (List LambdaCallee) := do
  let some (.struct s) := t | return []
  let some (have_, key, params) ← openCall? s | return []
  pure [{ key, owner := (key.dropEnd ".__call__".length).toString, params, sig := have_.sig, known := have_.names }]

/-- The type of the receiver `p` of a call, which may be a value that the program makes there. What
this reads is read again with the call, which finds the structs that it has made. -/
def typeOfReceiver? (r : Reader) (sc : Scope) (p : Place) : M (Option Ty) := do
  let written ← typeOf sc (.place p)
  let st ← get
  -- A call of a generic struct has a type of its own only once it is read.
  let isOpen := match written with
    | some (.struct x) => (signature? st.source x).any (!·.params.isEmpty)
    | _ => false
  if written.isSome && !isOpen then return written
  match (do typeOf sc (.place (← r.place sc p))).run (← get) with
  | .ok (t, st') =>
    set { st' with moves := st.moves, extra := st.extra, places := st.places }
    pure (t <|> written)
  | .error _ => pure written

/-- The methods named `m` that a call with a receiver of the type `t`, if that is known, may run, as
`withLambdas` takes them. -/
def methodsOf (m : Name) (t : Option Ty) : M (List LambdaCallee) := do
  let st ← get
  let source := st.source
  let instance? : Option (Name × List (Name × Meaning)) := match t with
    | some (.struct x) => st.structs.lookup (heldStruct x)
    | _ => none
  let own? : List (Name × Meaning) := match instance?, t with
    | some (_, given), some (.struct x) => given ++ [("Self", .type (st.ownStruct (heldStruct x)))]
    | _, _ => []
  let structs : List StructDecl := match instance? with
    | some (s, _) => source.structs.filter (·.name == s)
    | none => source.structs
  pure <| structs.flatMap fun sd =>
    ((sd.methods.filter (·.name == m)).zipIdx.map fun (fd, k) =>
      let own := (signature? source (signatureKey (some sd.name) m k)).getD {}
      { key := sd.name ++ "." ++ overloadName m k, owner := sd.name
        params := if sd.statics.contains (overloadName m k) then fd.params else fd.params.drop 1
        sig := { own with params := own.params ++ ((signature? source sd.name).getD {}).params }
        known := own? })

/-- The declarations that the call `p.m` may run with a receiver of the type `t`, if that is known: the
methods `m`, or the constant `m` of a type, as `withLambdas` takes them. -/
def memberCallees (r : Reader) (sc : Scope) (p : Place) (m : Name) (t : Option Ty) : M (List LambdaCallee) := do
  let methods ← methodsOf m t
  if !methods.isEmpty then return methods
  constantCallees r sc (← r.known { sc with static := true } (.field p m))

end MojoGrimoire.Comptime
