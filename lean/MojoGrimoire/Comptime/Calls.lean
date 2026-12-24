import MojoGrimoire.Comptime.Construct
import MojoGrimoire.Comptime.Reflection
import MojoGrimoire.Comptime.Lambdas
import MojoGrimoire.Comptime.Foreign
import MojoGrimoire.Comptime.PackTargets
import MojoGrimoire.Comptime.ValueCalls

/-!
The calls of a program, and its other expressions, with every name of
compile-time code replaced by what it stands for (`exprStep`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The number `x` where `rebind[t](x)` stands. In the pass that checks every
declaration it is a `t` when one of the two types is a parameter
(`tests/sweep/number-generic/README.md`). -/
def reboundNumber (sc : Scope) (t u : Ty) (x : Expr) : M Expr := do
  if t == u then return x
  let st ← get
  unless st.isOpenType t || st.isOpenType u do return ← erroneous sc (.typeMismatch t u)
  addExtra (.discard x)
  symbolFor (.other s!"rebind[{Print.tyText t}]({(norm st.table false x).key})") t

/-- The call `rebind[t](e)`, if the call of `g` is one. -/
def rebindCall? (r : Reader) (sc : Scope) (g : Name) (brackets : List BracketArg) (args : List Expr) :
    M (Option Expr) := do
  if g != "rebind" || (sc.names.lookup g).isSome || !(← candidates g).isEmpty then return none
  let ([(none, t)], [e]) := (brackets, args) | reject sc (.arityMismatch g 1 args.length)
  let .type t ← r.meaning sc .unknown t | notType sc t
  let e ← r.expr sc e
  if let some u ← typeOf sc e then
    if [t, u].all (· matches .num _ | .bool) then return ← reboundNumber sc t u e
  some <$> rebound sc t e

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
  if f == unpackCall then return .call f (← args.mapM (r.expr sc))
  if let ([.place q], true) := (args, ["len", "repr", "String"].contains f && (sc.names.lookup f).isNone) then
    if let some m@(.pack p n _) ← r.known sc q then
      if f == "String" then return ← (← writtenArgs r sc args).headD (.int 0) |> r.expr sc
      if f == "repr" then
        if let some q ← unwritable sc (packPlaces p n) then return .call f [.place q]
        let ts ← (packPlaces p n).mapM fun q => do pure ((← typeOf sc (.place q)).getD .unknown)
        return packRepr p ts !(← get).checking
      if sc.static then return ← erroneous sc (dynamicError (placeRoot q))
      return (← packSize? m).getD (.int n)
    if let some e := ((← r.known sc q).bind heldValues?).bind fun (t, es) => callOnValues f t es then return ← r.expr sc e
    if f == "len" then
      if let some m@(.types ..) ← r.known sc q then return (← packSize? m).getD (.int 0)
  let args ← if !args.any (· matches .call "$spread" _) then pure args else
    let g := (bracketed? (.var f)).elim f (·.1)
    match ← nameTargets g with
    | none => writtenArgs r sc args
    | targets => spreadPacks r sc targets args ((← isMade g).map Ty.struct)
  if f == ctValueCall then
    let [e] := args | outside "`comptime` with no value"
    return ← use r sc "" (← r.meaning { sc with static := true } .unknown e)
  if f == "conforms_to" then
    if let [a, b] := args then
      match ← r.meaning sc .unknown a, ← r.meaning sc .unknown b with
      | .type t, .traits ks => return ← conforms t ks
      | .type _, .type (.struct k) | .type _, .family k => return ← erroneous sc (.traitConformance k k)
      | _, _ => pure ()
  if f == "len" then
    if let [a] := args then
      let list := match a with
        | .place _ | .method _ "field_types" [] => true
        | _ => false
      if list then if let .ok (.fieldTypes t, st) := (r.meaning sc .unknown a).run (← get) then
        set st
        return ← fieldCount sc t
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
  let e : Expr := .call f args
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
      if (signature? p g).all (·.params.isEmpty) then return none
      let args ← args'
      return some (← (markIn? args).elim (constructOpen r sc g (Print.exprText 0 e) brackets args) pure)
    let cs ← candidates g
    if cs.isEmpty || cs.all fun (_, _, sig) => sig == {} then return none
    let args ← args'
    return some (← (markIn? args).elim (callOpen r sc g (Print.exprText 0 e) brackets args) pure)
  match bracketed? (.var f) with
  | some (g, brackets) =>
    if ← callsForeign sc g then return ← foreignCall r sc brackets args
    if g == "materialize" then
      if let [(none, e)] := brackets then
        if let .value e _ ← r.meaning { sc with static := true } .unknown e then return e
    if let some e ← rebindCall? r sc g brackets args then return e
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
  | some (.value (.place (.var g)) t) => do
    requestPlain r g
    callOf r sc f (Print.exprText 0 e) (.value (.place (.var g)) t) (← args')
  | some m => callOf r sc f (Print.exprText 0 e) m (← args')
  | none => pure (.call (← vectorCallee r sc f) (← args'))

/-- Calls the static method `m` of the struct `s`, whose own parameters the
arguments `args` give: `Box.make(4)`. `call` is the text of the call. -/
def staticOpen (r : Reader) (sc : Scope) (s m call : Name) (brackets : List BracketArg) (args : List Expr) :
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
    let x ← reachStruct r sc s params
    let m' ← methodOpen r sc x m call none brackets args
    if m'.startsWith "$error" then return .call m' []
    callMethod r (some x) m
    pure (.method (.var x) m' args)
  firstOf (reject sc (.unknownAttribute s m)) one (sd.methods.filter (·.name == m))

/-- Whether some method of the program named `m`, or an initializer, has
parameters in brackets. -/
def isOpenMethod (m : Name) : M Bool := do
  let p := (← get).source
  let ends (key : Name) := ((key.splitOn "#").headD "").endsWith ("." ++ m)
  pure (p.signatures.any (ends ·.1) || p.generics.any (ends ·.1))

/-- Reads a call of the method `m` of `p` with `brackets` after its name. A
member of a type that is a type itself creates a value: `Self.T()`. -/
def methodCall (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets : List BracketArg)
    (args : List Expr) : M Expr := do
  let call := Print.exprText 0 (.method p m args)
  if let some pack ← r.known sc p then
    if pack matches .types .. | .pack .. then
      if m == "__len__" && args.isEmpty then return (← packSize? pack).getD (.int 0)
      return ← erroneous sc (.unknownAttribute (placeRoot p) m)
  let args ← match ← methodTargets m with
    | none => writtenArgs r sc args
    | targets => spreadPacks r sc targets args
  let args ← (← withLambdas (methodsOf m) args).mapM (r.expr sc)
  let generic ← isOpenMethod m
  let finish (x : Name) (q : Place) (args : List Expr) (isType : Bool := false) : M Expr := do
    let m' ← if generic then methodOpen r sc x m call (if isType then none else some (.place q)) brackets args
      else libraryName r sc m brackets
    if m'.startsWith "$error" then return .call m' []
    callMethod r (if x.isEmpty then none else some x) m
    let more ← hiddenArgs (x ++ "." ++ m')
    if more.isEmpty then keep sc q
    pure (.method q m' (args ++ more))
  match ← r.known sc p with
  | some (.type t) => if isLiteralType t then return ← erroneous sc (.unknownAttribute (Print.tyText t) m)
  | _ => pure ()
  match ← r.known sc p with
  | some (.handle t) => if m == "T" then constructed r sc t call args else ask r sc t m brackets args
  | some (.fieldTypes t) => askTypes r sc t m brackets args
  | some (.family s) =>
    if s == reflectWord then erroneous sc (.arityMismatch s 1 0) else staticOpen r sc s m call brackets args
  | some (.type t) =>
    match (← memberOf t m), t with
    | some k, _ => callOf r sc m call (← force r sc k) args
    | none, .struct x => do
      if m == "__init__" && generic then return ← initOpen r sc x call brackets args
      finish x (.var x) (← withTraitValues r p m (pure (some t)) args) true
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
    if let .index q _ := p then
      if (← r.known sc q) matches some (.pack ..) then return ← erroneous sc (.transferFromElement p)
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
      if (← r.known sc q) matches some (.handle _) | some (.fieldTypes _) then
        return ← methodCall r sc q m (indexArgs i) args
      if ← isOpenMethod m then return ← methodCall r sc q m (indexArgs i) args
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
          if let some e ← rebindCall? r sc g brackets args then return e
          let p := (← get).source
          if p.structs.any (·.name == g) && (signature? p g).isSome then
            let args ← args.mapM (r.expr sc)
            return ← (markIn? args).elim (constructOpen r sc g (Print.exprText 0 e) brackets args) pure
          if (← candidates g).any fun (_, _, sig) => sig != {} then
            let args ← args.mapM (r.expr sc)
            return ← (markIn? args).elim (callOpen r sc g (Print.exprText 0 e) brackets args) pure
      match ← r.known sc p with
      | some (.handle _) => return ← erroneous sc (.arityMismatch reflectWord 0 args.length)
      | some m => unless m.isVariable do return ← callOf r sc "" (Print.exprText 0 e) m (← args.mapM (r.expr sc))
      | none => pure ()
    let c ← r.expr sc c
    let args ← args.mapM (r.expr sc)
    callResult sc (← r.ty sc t) c args
  | .withDrops .. | .temp .. => pure e

end MojoGrimoire.Comptime
