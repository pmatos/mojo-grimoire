import MojoGrimoire.Comptime.Called
import MojoGrimoire.Comptime.Construct
import MojoGrimoire.Comptime.Reflection
import MojoGrimoire.Comptime.Lambdas
import MojoGrimoire.Comptime.Foreign
import MojoGrimoire.Comptime.Globals
import MojoGrimoire.Comptime.OpenCalls
import MojoGrimoire.Comptime.ValueCalls
import MojoGrimoire.Comptime.Operators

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
  if f == ctValueCall then
    let [e] := args | outside "`comptime` with no value"
    return ← use r sc "" (← r.meaning { sc with static := true } .unknown e)
  if f == "conforms_to" then
    if let [a, b] := args then
      match ← r.meaning sc .unknown a, ← r.meaning sc .unknown b with
      | .type t, .traits ks => return ← conforms t ks
      | .type _, .type (.struct k) | .type _, .family k .. => return ← erroneous sc (.traitConformance k k)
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
  let open_ : M (Option Expr) := do
    let some (m, brackets) ← openCallee r sc (.var f) | return none
    let args ← args'
    return some (← (markIn? args).elim (callFamily r sc (Print.exprText 0 e) 100 m brackets args) pure)
  match bracketed? (.var f) with
  | some (g, brackets) =>
    if ← callsForeign sc g then return ← foreignCall r sc brackets args
    if ← callsGlobal sc g then return ← globalCall r sc brackets args
    if g == "materialize" then
      if let [(none, e)] := brackets then
        if let .value e _ ← r.meaning { sc with static := true } .unknown e then return e
    if let some e ← rebindCall? r sc g brackets args then return e
    let g := sc.real g
    match sc.names.lookup g with
    | some .dynamic => if ← isOpenClosure sc (.var g) then return ← callValueAt r sc (.var g) brackets args
    | some (.held p) => if ← isOpenClosure sc p then return ← callValueAt r sc p brackets args
    | _ => pure ()
    if let some e ← open_ then return e
    if (sc.names.lookup g).isNone && !(← candidates g).isEmpty then
      return ← erroneous sc (.arityMismatch g 0 brackets.length)
  | none =>
    if ← callsForeign sc f then return ← foreignCall r sc [] args
    if ← callsGlobal sc f then return ← globalCall r sc [] args
    if let some e ← open_ then return e
  match ← r.known sc (.var f) with
  | some (.value (.place (.var g)) t) => do
    requestPlain r g
    callOf r sc f (Print.exprText 0 e) (.value (.place (.var g)) t) (← args')
  | some m => callOf r sc f (Print.exprText 0 e) m (← args')
  | none => pure (.call (← vectorCallee r sc f) (← args'))

/-- Calls the static method `m` of the struct `s`, whose own parameters the
arguments `args` give: `Box.make(4)`. `call` is the text of the call. -/
def staticOpen (r : Reader) (sc : Scope) (s : Name) (start : Start) (m call : Name) (brackets : List BracketArg)
    (args : List Expr) :
    M Expr := do
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  let sig := (signature? (← get).source s).getD {}
  let one (fd : FunDecl) : M Expr := do
    let i := sd.methods.findIdx (· == fd)
    let key := s ++ "." ++ overloadName m ((sd.methods.take i).countP (·.name == m))
    let given ← match filledBy (← get).source key fd.params args with
      | .ok given => pure given
      | .error why => reject sc (misfit m fd.params.length args.length why)
    let params ← bindParams r sc s sig [] [] (start := start) fun f =>
      inferFrom r sc (structScope s) given f >>= inferDefaults r key fd.params [] args
    let x := heldStruct (← reachStruct r sc s params)
    let m' ← methodOpen r sc x m call none brackets args
    if m'.startsWith "$error" then return .call m' []
    callMethod r (some x) m
    pure (.method (.var x) m' args)
  firstOf (reject sc (.unknownAttribute s m)) one (sd.methods.filter (·.name == m))

/-- Reads a call of the method `m` of `p` with `brackets` after its name. A
member of a type that is a type itself creates a value: `Self.T()`. A constant
of the type `StaticString` keeps it where a literal lacks the method. -/
def methodCall (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets : List BracketArg)
    (args : List Expr) : M Expr := do
  let call := Print.exprText 0 (.method p m args)
  let args ← (← withLambdas (methodsOf m) args).mapM (r.expr sc)
  let generic ← isOpenMethod m
  let finish (x : Name) (q : Place) (args : List Expr) (isType : Bool := false) : M Expr := do
    let m' ← if generic then methodOpen r sc x m call (if isType then none else some (.place q)) brackets args
      else libraryName r sc m brackets
    if m'.startsWith "$error" then return .call m' []
    callMethod r (if x.isEmpty then none else some x) m
    let more ← hiddenArgs (heldStruct x ++ "." ++ m')
    if more.isEmpty then keep sc q
    pure (.method q m' (args ++ more))
  match ← r.known sc p with
  | some (.type t) => if isLiteralType t then return ← erroneous sc (.unknownAttribute (Print.tyText t) m)
  | _ => pure ()
  match ← r.known sc p with
  | some (.handle t) => if m == "T" then constructed r sc t call args else ask r sc t m brackets args
  | some (.fieldTypes t) => askTypes r sc t m brackets args
  | some (.family s given closed) =>
    if s == reflectWord then erroneous sc (.arityMismatch s 1 0) else staticOpen r sc s (given, closed) m call brackets args
  | some (.type t) =>
    match (← memberOf t m), t with
    | some k, _ => match ← force r sc k with
      | k@(.family ..) => callFamily r sc call 100 k brackets args
      | k => callOf r sc m call k args
    | none, .struct x => do
      if m == "__init__" && generic then return ← initOpen r sc x call brackets args
      finish x (.var (heldStruct x)) (← withTraitValues r p m (pure (some t)) args) true
    | none, t => pure (if m == danglingName && args.isEmpty && isPointer t then danglingPointer t else
      .method (.var (Print.tyText t)) m args)
  | _ =>
    let checking := (← get).checking
    -- The pass that computes nothing has refused a constant that is a literal.
    let q ← match ← r.place sc p with
      | .deref k (.str s) =>
        let kept := m == "unsafe_ptr" && !checking && !(p matches .deref ..)
        pure (.deref k (if kept then .call "StaticString" [.str s] else .str s))
      | q => pure q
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
  if m == "__getitem__" && args.isEmpty then
    if let some c@(.family ..) ← r.known sc p then return ← use r sc (placeRoot p) (← applied r sc c [])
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
  if let some (p, brackets, args) ← calledValue? r sc e then
    return ← methodCall r sc p "__call__" brackets args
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
      if let some part ← openPart? r sc p then return ← partCall r sc part (Print.exprText 0 e)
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
  | .call f args =>
    if let [.place p, x] := args then if let some e ← inPlaceStep r sc f (Print.exprText 0 e) p x then return e
    callStep r sc f args
  | .method p m args => methodStep r sc p m args
  | .unary op a => .unary op <$> r.expr sc a
  | .binary op a b =>
    if op == .eq || op == .ne then
      if let some (.type t) ← typeOrTraits? r sc a then
        if let some (.type u) ← typeOrTraits? r sc b then return ← sameType t u (op == .eq)
      if let some e ← sameDType? r sc a b (op == .eq) then return e
    -- The comparison and the shift of a number of lanes are those of an `Int`.
    let a ← if compares op || op matches .shiftLeft | .shiftRight then asInt r sc a else r.expr sc a
    let b ← asInt r sc b
    return (← operatorStep r sc op (Print.exprText 0 e) a b).getD (.binary op a b)
  | .list t es => do
    if let some (g, args) := openApplied? t then
      return ← callFamily r sc g 100 (.family g [] []) args (← es.mapM (r.expr sc))
    if let .struct s := t then
      if let (g, [args]) := splitText s then
        if opensLibrary (← get).source g args then
          return ← callFamily r sc g 100 (.family g [] []) args (← es.mapM (r.expr sc))
    match t, es with
    | .struct s, [.call f args] =>
      let (b, os) := heldParts s
      if os.isEmpty || b != f then return .list (← r.ty sc t) [← r.expr sc (.call f args)]
      if let some x := ownCopy? (← get) sc b os then
        return .list (.struct (withOrigins x os)) [.call (heldStruct x) (← args.mapM (r.expr sc))]
      -- The brackets that the call leaves open get their values from its arguments.
      match ← r.expr sc (.call f args) with
      | e@(.call x args) => pure (if x.startsWith "$" then e else .list (.struct (heldName x os)) [.call x args])
      | .list (.struct x) [.call b args] => pure (.list (.struct (withOrigins x os)) [.call b args])
      | e => pure (.list (← r.ty sc t) [e])
    | _, _ => pure (.list (← r.ty sc t) (← es.mapM (r.expr sc)))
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
          if ← callsGlobal sc g then return ← globalCall r sc brackets args
          if g == "materialize" then
            if let [(none, e)] := brackets then
              if let .value e _ ← r.meaning { sc with static := true } .unknown e then return e
          if let some e ← rebindCall? r sc g brackets args then return e
      if let some (m, brackets) ← openCallee r sc p then
        let args ← args.mapM (r.expr sc)
        return ← (markIn? args).elim (callFamily r sc (Print.exprText 0 e) 100 m brackets args) pure
      match ← r.known sc p with
      | some (.handle _) => return ← erroneous sc (.arityMismatch reflectWord 0 args.length)
      | some m => unless m.isVariable do return ← callOf r sc "" (Print.exprText 0 e) m (← args.mapM (r.expr sc))
      | none => pure ()
    let c ← r.expr sc c
    let args ← args.mapM (r.expr sc)
    callResult sc (← r.ty sc t) c args
  | .withDrops .. | .temp .. => pure e

end MojoGrimoire.Comptime
