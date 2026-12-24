import MojoGrimoire.Comptime.Lambdas
import MojoGrimoire.Comptime.Foreign
import MojoGrimoire.Comptime.ValueCalls

/-!
The calls of a program, and its other expressions, with every name of
compile-time code replaced by what it stands for (`exprStep`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The call `rebind[T](x)` that the arguments `brackets` and `args` of the name
`g` are: `x`, which has the type `T` already where it runs. In the pass that
checks every declaration it is a `T` when one of the two types is a parameter
(`tests/sweep/number-generic/README.md`). -/
def rebound? (r : Reader) (sc : Scope) (g : Name) (brackets : List BracketArg) (args : List Expr) :
    M (Option Expr) := do
  let ([(none, t)], [x]) := (brackets, args) | return none
  let p := (← get).source
  if g != "rebind" || (sc.names.lookup g).isSome || p.funs.any (·.name == g) then return none
  let .type t ← r.meaning sc .unknown t | notType sc t
  let x ← r.expr sc x
  let some u ← typeOf sc x | return some x
  unless [t, u].all (fun t => t == .bool || t.vector?.isSome) do outside "`rebind` of a value that is no number"
  if t == u then return some x
  let st ← get
  let isOpen (t : Ty) : Bool := st.isOpenType t || t.vector?.any (·.isOpen)
  unless isOpen t || isOpen u do return some (← erroneous sc (.typeMismatch t u))
  addExtra (.discard x)
  some <$> symbolFor (.other s!"rebind[{Print.tyText t}]({(norm st.table false x).key})") t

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

/-- The type with cases and parameters that a pattern names as `s`, whichever
arguments it writes: the pattern matches a value of the type with any others
too (#1810). -/
def casesNamed? (r : Reader) (sc : Scope) (s : Name) : M (Option Name) := do
  if s == "Self" then
    let some (.type (.struct x)) ← r.known sc (.var s) | return none
    return ((← get).out.cases.find? (·.name == x)).bind fun t => if t.origin == "" then none else some t.origin
  let p := (← get).source
  let g := (nameParts s).elim s (·.1)
  pure (if p.cases.any (·.name == g) && (signature? p g).isSome then some g else none)

/-- The pattern `f(args)` for a case, when it names a type with parameters
(`casesNamed?`). -/
def casePattern? (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M (Option Expr) := do
  match f, args with
  | "$member", [.place (.field (.var s) c)] =>
    pure ((← casesNamed? r sc s).map fun g => .call f [.place (.field (.var g) c)])
  | "$case", .list t [] :: ps | "$case()", .list t [] :: ps =>
    let some s := (match t with
      | .struct s => some s
      | .fn _ t _ => appliedGeneric? t
      | _ => none) | return none
    let some g ← casesNamed? r sc s | return none
    pure (some (.call f (.list (.struct g) [] :: (← ps.mapM (r.expr sc)))))
  | _, _ => pure none

/-- One step of the reading of a call of the name `f`. -/
def callStep (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M Expr := do
  if f == ctValueCall then
    let [e] := args | outside "`comptime` with no value"
    return ← use r sc "" (← r.meaning { sc with static := true } .unknown e)
  if f == "conforms_to" then
    if let [a, b] := args then
      if let (.type t, .traits ks) := (← r.meaning sc .unknown a, ← r.meaning sc .unknown b) then
        return ← conforms t ks
  if let some k := (dtypeName? (.call f args)).filter fun k => (NumTy.ofDType? k).isSome then
    -- Where it stands tells its type, once inference knows it.
    if (← sourceStruct? "DType").any isLibraryDType then
      let _ ← runningDType r (dtypeValue k)
  if (loopBinding? f).isSome then
    if let [bound, source, rest] := args then return ← clauseStep r sc f bound source rest
  let f := sc.real f
  let called := match bracketed? (.var f) with
    | some (g, _) => sc.real g
    | none => f
  let args ← withLambdas (calleesOf called) args
  let args' := args.mapM (if takesLength f then asInt r sc else r.expr sc)
  if f != "Self" && baseName f == "Self" then
    -- An initializer that a case of the type calls (#1810).
    if let some (.type (.struct x)) ← r.known sc (.var "Self") then
      return .call (x ++ (f.drop 4).toString) (← args')
  if let some e ← casePattern? r sc f args then return e
  if f.startsWith "$" then
    -- A function of the library under a name that no program can write (#1821).
    requestPlain r f
    return .call f (← args')
  match sc.names.lookup f with
  | some .dynamic =>
    if sc.static then return ← erroneous sc (dynamicError f)
    return ← callValueAt r sc (.var f) [] args
  | some (.held p) =>
    if sc.static then return ← erroneous sc (dynamicError f)
    return ← callValueAt r sc p [] args
  | some .uncaptured => return ← use r sc f .uncaptured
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
    if ← callsForeign sc g then return ← foreignCall r sc brackets args
    if g == "materialize" then
      if let [(none, e)] := brackets then
        if let .value e _ ← r.meaning { sc with static := true } .unknown e then return e
    if let some e ← rebound? r sc g brackets args then return e
    let g := sc.real g
    match sc.names.lookup g with
    | some .dynamic => if ← isOpenClosure sc (.var g) then return ← callValueAt r sc (.var g) brackets args
    | some (.held p) => if ← isOpenClosure sc p then return ← callValueAt r sc p brackets args
    | _ => pure ()
    if let some e ← open_ g brackets then return e
    if (sc.names.lookup g).isNone && !(← candidates g).isEmpty then
      return ← erroneous sc (.arityMismatch g 0 brackets.length)
  | none =>
    if ← callsForeign sc f then return ← foreignCall r sc [] args
    if let some e ← open_ f [] then return e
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
  | some m => do let _ ← args'; use r sc f m
  | none => pure (.call (← vectorCallee r sc f) (← args'))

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
    let params ← bindParams r sc s sig [] [] fun f => inferFrom sc given f >>= inferDefaults r key fd.params [] args
    let x ← requestStruct r s params
    let m' ← methodOpen r sc x m brackets args
    callMethod r (some x) m
    pure (.method (.var x) m' args)
  firstOf (reject sc (.unknownAttribute s m)) one (sd.methods.filter (·.name == m))

/-- Reads a call of the method `m` of `p` with `brackets` after its name. A
member of a type that is a type itself creates a value: `Self.T()`. -/
def methodCall (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets : List BracketArg)
    (args : List Expr) : M Expr := do
  let args ← (← withLambdas (methodsOf m) args).mapM (r.expr sc)
  let source := (← get).source
  let generic := source.structs.any fun sd =>
    (signature? source (sd.name ++ "." ++ m)).isSome || (signature? source (sd.name ++ "." ++ m ++ "#1")).isSome
  let finish (x : Name) (q : Place) (args : List Expr) : M Expr := do
    let m' ← if generic then methodOpen r sc x m brackets args else libraryName r sc m brackets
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
      | k => use r sc m k
    | none, .struct x => finish x (.var x) (← withTraitValues r p m (pure (some t)) args)
    | none, t => pure (if m == danglingName && args.isEmpty && isPointer t then danglingPointer t else
      .method (.var (Print.tyText t)) m args)
  | _ =>
    let q ← r.place sc p
    if (← get).checking && ["join", "interleave", "split", "deinterleave"].contains m then
      if ((← typeOf sc (.place q)).bind Ty.lanes?).any (·.isOpen) then
        outside "a vector of twice or half an unknown number of lanes"
    if !(← get).closures.isEmpty then
      match ← typeOf sc (.place q) with
      | some (.struct x) =>
        if (← closureField? x m) then return ← callValueAt r sc (.field q m) brackets args
      | _ => pure ()
    if sc.callsByBound then
      let some (.struct x) ← typeOf sc (.place q) | pure ()
      if (((findStruct (← get).out x).bind (·.fields.lookup m)).any fun t => t matches .struct _) then
        return ← callValueAt r sc (.field q m) brackets args
    let args ← withTraitValues r p m (typeOf sc (.place q)) args
    if !generic && isVariantMethod m && !brackets.isEmpty then
      let ts ← brackets.mapM fun (_, e) => return match ← typeOrTraits? r sc e with
        | some (.type t) => Print.tyText t
        | _ => ""
      return .method q (m ++ "[" ++ ", ".intercalate ts ++ "]") args
    if !generic && m == "get" then if let [(_, e)] := brackets then
      if let .value e _ ← r.meaning { sc with static := true } .int e then
        return .method q (m ++ "[" ++ Print.exprText 0 e ++ "]") args
    -- The type of `q` matters where several methods have the name.
    let structs := ((← get).uncalled.filter (·.2.1 == m)).map (·.1)
    if !generic && structs.eraseDups.length < 2 && (← get).refs.isEmpty then finish "" q args else
    match ← typeOf sc (.place q) with
    | some (.struct x) => finish x q args
    | _ => finish "" q args

/-- Whether some method of the program named `m` has parameters in brackets.
-/
def isOpenMethod (m : Name) : M Bool := do
  let p := (← get).source
  let ends (key : Name) := ((key.splitOn "#").headD "").endsWith ("." ++ m)
  pure (p.signatures.any (ends ·.1) || p.generics.any (ends ·.1))

/-- One step of the reading of a call of the method `m` of `p`. -/
def methodStep (r : Reader) (sc : Scope) (p : Place) (m : Name) (args : List Expr) : M Expr := do
  if args.isEmpty then
    if let some e ← askedDType? r sc p m then return e
  let g := ((bracketed? (.var m)).map (·.1)).getD m
  if otherDTypes.contains g then
    if let some (.type t) ← r.known sc p then
      if t == dtypeTy then let _ ← dtypeMember sc g
  match bracketed? (.var m) with
  | some (m', brackets) => do
    if vectorParameters.contains m' && !(← isOpenMethod m') then
      methodCall r sc p (← vectorCallee r sc m) [] args
    else methodCall r sc p m' brackets args
  | none => methodCall r sc p m [] args

/-- One step of the reading of an expression. -/
def exprStep (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  match e with
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => pure e
  | .place p =>
    if ← callsForeign sc ((bracketed? p).elim (placeRoot p) (·.1)) then outside "a C function as a value"
    match ← r.known sc p with
    | some m =>
      let e ← use r sc (placeRoot p) m
      if let .place q := e then if m.isVariable then keep sc q
      pure e
    | none =>
      if let some k := dtypeName? e then
        if (← sourceStruct? "DType").isNone then return ← runningDType r (← dtypeMember sc k)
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
    | some .uncaptured => use r sc (placeRoot p) .uncaptured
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
      if let some e ← sameDType? r sc a b (op == .eq) then return e
    -- The comparison and the shift of a number of lanes are those of an `Int`.
    let a ← if compares op || op matches .shiftLeft | .shiftRight then asInt r sc a else r.expr sc a
    pure (.binary op a (← asInt r sc b))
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
          if ← callsForeign sc g then return ← foreignCall r sc brackets args
          if g == "materialize" then
            if let [(none, e)] := brackets then
              if let .value e _ ← r.meaning { sc with static := true } .unknown e then return e
          if let some e ← rebound? r sc g brackets args then return e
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
