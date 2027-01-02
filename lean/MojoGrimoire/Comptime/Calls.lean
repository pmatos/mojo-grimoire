import MojoGrimoire.Comptime.NamedCalls

/-!
The method calls of a program, and its other expressions, with every name of
compile-time code replaced by what it stands for (`exprStep`). The calls of a name are in
`NamedCalls`.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Reads a call of the method `m` of `p` with `brackets` after its name. A
member of a type that is a type itself creates a value: `Self.T()`. A constant
of the type `StaticString` keeps it where a literal lacks the method. -/
def methodCall (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets : List BracketArg)
    (args : List Expr) : M Expr := do
  let call := Print.exprText 0 (.method p m args)
  if let some pack ← r.known sc p then
    if pack matches .types .. | .pack .. then
      if m == "__len__" && args.isEmpty then return (← packSize? pack).getD (.int 0)
      return ← erroneous sc (.unknownAttribute (placeRoot p) m)
  if brackets.isEmpty then if let some e ← namedIndexValue? r sc (if m == "__init__" then p else .field p m) args then return e
  if let some e ← inlinedMethod? r sc p m brackets args then return e
  if let some e ← openMemberCall? r sc p m brackets args then return e
  let args ← match ← methodTargets m with
    | none => writtenArgs r sc args
    | targets => spreadPacks r sc targets args
  if m == "deinit_with" then if ← endsByConstant r sc p args then return ← erroneous sc (.typeMismatch .bool .unknown)
  let args ← if m == "deinit_with" then endingLambda r sc p args else pure args
  let args ← lambdasInOrder r sc (methodsMayRun r sc p m brackets) args
  let args ← (← withLambdas r sc (do memberCallees r sc p m (← typeOfReceiver? r sc p)) args).mapM (r.expr sc)
  if let some e ← indexMember? r sc p m args then return e
  let brackets ← withTraitBrackets r sc p m brackets
  let brackets ← match ← withStructBrackets r sc p m brackets with
    | .ok all => pure all
    | .error e => return ← erroneous sc e
  let generic ← isOpenMethod m
  let args ← if generic then args.mapM onlyPlain else pure args
  let finish (x : Name) (q : Place) (args : List Expr) (isType : Bool := false) (via : Option Name := none) : M Expr := do
    -- Two traits of a type parameter ask for this method.
    if let some (_, _, e) := (← get).missing.find? fun (y, n, e) => y == x && n == m && e == .ambiguousCall m then
      return ← erroneous sc e
    let m' ← if generic then methodOpen r sc x m call (if isType then none else some (.place q)) brackets args
      else if (← get).checking && resizing.contains m && brackets.isEmpty then resizedName sc m (← typeOf sc (.place q))
      else libraryName r sc m brackets
    if m'.startsWith "$error" then return .call m' []
    callMethod r (if x.isEmpty then none else some x) m
    let more ← methodPasses sc x m' args
    if more.isEmpty then keep sc q
    pure (.method q (via.getD m') (args ++ more))
  if let some e ← memberMade? r sc p m call args then return e
  let known ← receiverMeaning r sc p
  match known with
  | some (.type t) => if isLiteralType t then return ← erroneous sc (.unknownAttribute (Print.tyText t) m)
  | _ => pure ()
  match known with
  | some (.handle t) => if m == "T" then constructed r sc t call args else ask r sc t m brackets args
  | some (.fieldTypes t) => askTypes r sc t m brackets args
  | some (.family s given closed) =>
    if s == reflectWord then erroneous sc (.arityMismatch s 1 0)
    else if (sliceOf m).isSome then erroneous sc (.typeMismatch .int .unknown) else staticOpen r sc s (given, closed) m call brackets args
  | some (.type t) =>
    if let some e ← staticInit? r sc t m brackets args then return e
    match (← memberOf t m), t with
    | some k, _ => match ← force r sc k with
      | k@(.family ..) => callNamed r sc "" call k brackets args
      | k => callMember r sc t m call k args
    | none, .struct x => do
      if m == "__init__" && generic then return ← initOpen r sc x call brackets args
      let args ← withTraitValues r sc p m (pure (some t)) args true
      finish x (.var (namedReceiver x)) args true (← if generic then pure none else viaTraitName p m (some t))
    | none, t => do
      if m == danglingName && args.isEmpty && isPointer t then return danglingPointer t
      pure (.method (.var (Print.tyText t)) (← if isVariantMethod m && !brackets.isEmpty then typedCallee r sc m brackets else pure m) args)
  | _ =>
    if let some t ← calledType? sc p m then return ← constructed r sc t call args
    let checking := (← get).checking
    -- The pass that computes nothing has refused a constant that is a literal.
    let q ← match ← r.place sc p with
      | .deref k (.str s) =>
        let kept := m == "unsafe_ptr" && !checking && !(p matches .deref ..)
        pure (.deref k (if kept then .call "StaticString" [.str s] else .str s))
      | q => pure q
    noteCalled sc (.place (.field q m)) (typeOf sc (.place (.field q m)))
    if !(← get).closures.isEmpty then
      match ← typeOf sc (.place q) with
      | some (.struct x) =>
        if (← closureField? x m) then return ← callValueAt r sc (.field q m) brackets args
      | _ => pure ()
    if sc.callsByBound || (← get).opens then
      let some (.struct x) ← typeOf sc (.place q) | pure ()
      if (((findStruct (← get).out x).bind (·.fields.lookup m)).any fun t => t matches .struct _) then
        return ← callValueAt r sc (.field q m) brackets args
    let args ← withTraitValues r sc p m (typeOf sc (.place q)) args
    if !generic && severalMeet (← get).source m then
      let t ← typeOf sc (.place q)
      if let (some via, some (.struct x)) := (← viaTraitName p m t, t) then return ← finish x q args (via := some via)
    if !generic then if let some e ← libraryBrackets? r sc q m brackets args then return e
    -- The type of `q` matters where several methods have the name.
    let structs := ((← get).uncalled.filter (·.2.1 == m)).map (·.1)
    let ambiguous := (← get).missing.any fun (_, n, e) => n == m && e == .ambiguousCall m
    if !generic && !ambiguous && structs.eraseDups.length < 2 && (← get).refs.isEmpty then finish "" q args else
    match ← typeOf sc (.place q) with
    | some (.struct x) => finish x q args
    | _ => finish "" q args

/-- One step of the reading of a call of the method `m` of `p`. -/
def methodStep (r : Reader) (sc : Scope) (p : Place) (m : Name) (args : List Expr) : M Expr := do
  if let some e ← extensionCall? r sc p m args then return e
  let m := writtenMethod m
  if m == "__getitem__" && args.isEmpty then
    if let some c@(.family ..) ← r.known sc p then return ← use r sc (placeRoot p) (← applied r sc c [])
  refuseHeld r sc p m args
  if args.isEmpty then
    if let some e ← askedDType? r sc p m then return e
  checkDTypeCall r sc p (((bracketed? (.var m)).map (·.1)).getD m)
  let p ← dtypeLayout r sc p m
  match bracketed? (.var m) with
  | some (n, brackets) => do
    if ← onVector r sc p n then methodCall r sc p (← vectorCallee r sc m) [] args
    else if let some f ← constantCallee? r sc m n brackets then methodCall r sc p f [] args
    else methodCall r sc p n brackets args
  | none => methodCall r sc p m [] args

/-- One step of the reading of an expression. -/
def exprStep (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  readOperations r
  refuseUses r sc e
  if let some (p, brackets, args) ← calledValue? r sc e then
    let c := match e with
      | .callValue _ c _ => if brackets.isEmpty then c else .place p
      | _ => .place p
    noteCalled sc c (do typeOf sc (.place (← r.place sc p)))
    return ← methodCall r sc p "__call__" brackets args
  match e with
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => pure e
  | .place p =>
    let (g, brackets) := (bracketed? p).getD (placeRoot p, [])
    if ← callsForeign sc g then return ← foreignFunction r sc brackets
    match ← r.known sc p with
    | some m =>
      let e ← use r sc (placeRoot p) m
      if let .place q := e then if m.isVariable then keep sc q
      pure e
    | none =>
      if let some e ← readPart? r sc p then return e
      if let some k := dtypeName? e then
        if (← sourceStruct? "DType").isNone && !isDTypeMethod k then return ← runningDType r (← dtypeMember sc k)
      let q ← r.place sc p
      keep sc q
      pure (.place q)
  | .transfer p =>
    if ← hasNoPlace r sc p then return ← erroneous sc (.transferFromElement p)
    match ← r.known sc p with
    | some .dynamic | some (.held _) | none =>
      if (← numberDType? sc p).isSome then return ← erroneous sc (.transferFromConstant p)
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
    refuseHeld r sc p "copy" []
    if let some e ← indexMember? r sc p "copy" [] then return e
    let q ← r.place sc p
    if let some e ← neverCopied? sc q then return e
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
  | .call "$ordering" [e] => orderingStep r sc e
  | .call f args =>
    if let [.place p, x] := args then if let some e ← inPlaceStep r sc f (Print.exprText 0 e) p x then return e
    callStep r sc f (← ownIndices r sc f args)
  | .method p m args => methodStep r sc p m args
  | .unary op a => .unary op <$> r.expr sc a
  | .binary op _ _ =>
    let (sc, .binary _ a b) ← if sc.static then constantMembers r sc .unknown e else pure (sc, e) | pure e
    if let some e ← refusedOperator r sc op a b then return ← erroneous sc e
    if compares op then if let some e ← typesCompared? r sc op a b then return e
    if op == .eq || op == .ne then
      if let some e ← sameDType? r sc a b (op == .eq) then return e
    let a ← r.expr sc a
    let b ← r.expr sc b
    return (← operatorStep r sc op (Print.exprText 0 e) a b).getD (.binary op a b)
  | .list t es => do
    let applied (g : Name) (args : List BracketArg) : M Expr := do
      let es ← withLambdas r sc (familyCallees r sc (.family g [] []) args) es
      callFamily r sc g 100 (.family g [] []) args (← es.mapM (r.expr sc))
    if let some (g, args) := openApplied? t then
      return ← applied g args
    if let .struct s := t then
      if let (g, [args]) := splitText s then
        if opensLibrary (← get).source g args then
          return ← applied g args
    match t, es with
    | .struct s, [.call f args] =>
      let (b, os) := heldParts s
      if os.isEmpty || b != f then return .list (← r.ty sc t) [← r.expr sc (.call f args)]
      if let some x := ownCopy? (← get) sc b os then
        return .list (.struct (withOrigins x os)) [.call (heldStruct x) (← args.mapM (r.expr sc))]
      -- The brackets that the call leaves open are filled from its arguments.
      match ← r.expr sc (.call f args) with
      | e@(.call x args) => pure (if x.startsWith "$" then e else .list (.struct (heldName x os)) [.call x args])
      | .list (.struct x) [.call b args] => pure (.list (.struct (withOrigins x os)) [.call b args])
      | e => pure (.list (← r.ty sc t) [e])
    | _, _ =>
      -- `Optional[def(Int) thin -> Int](lambda x: x)` gives the types too.
      let source := (← get).source
      let es := match t with
        | .fn ps g _ =>
          if appliedGeneric? g == some "Optional" then es.map (withTypes (withNamedFunctions source {} (ps.types.headD .unknown))) else es
        | _ => es
      pure (.list (← r.ty sc t) (← es.mapM (r.expr sc)))
  | .listInit t es =>
    let t ← Comptime.elementTy r sc t
    if let some e ← lackedByValues r sc "List" es then return ← erroneous sc e
    pure (.listInit t (← es.mapM (r.expr sc)))
  | .callValue t c args =>
    if let some e ← indexCall? r sc e then return e
    if let .place (.index (.field q m) i) := c then
      if ← onVector r sc q m then return ← methodStep r sc q (Print.placeText (.index (.var m) i)) args
      if (← isOpenMethod m) || (← r.known sc q) matches some (.handle _) | some (.fieldTypes _) then
        return ← methodCall r sc q m (indexArgs i) args
      if let some e ← hashBrackets? r sc q m (indexArgs i) args then return e
      if let some e := refusedMethodBrackets (← get).source m then return ← erroneous sc e
    if let .place (.field q m) := c then return ← methodStep r sc q m args
    if let .place (.var g) := c then return ← callStep r sc g args
    if let some (q, brackets) := bracketsAfter? c then
      if let some p ← openClosure? r sc q then return ← callValueAt r sc p brackets args
    if let .place p := c then
      if let some (g, brackets) := bracketed? p then
        let g := sc.real g
        if (sc.names.lookup g).isNone then
          if ← callsForeign sc g then return ← foreignCall r sc brackets (← spreadArgs r sc g args)
          if g == addressCallee then return ← addressCall r sc brackets (← spreadArgs r sc g args)
          if ← callsGlobal sc g then return ← globalCall r sc brackets args
          if let some e ← rebindCall? r sc g brackets args then return e
          if let some e ← bracketCall? r sc g brackets args then return e
      if let some (m, brackets) ← openCallee r sc p then
        let inOrder : M (List MayRun) := match m with
          | .family g given closed => mayRun g brackets (given, closed)
          | _ => pure []
        let args ← lambdasInOrder r sc inOrder args
        let args ← (← withLambdas r sc (familyCallees r sc m brackets) args).mapM (r.expr sc)
        return ← callNamed r sc "" (Print.exprText 0 e) m brackets args
      if let some (g, brackets) := bracketed? p then
        if let some e ← refusedBrackets sc g brackets then return ← erroneous sc e
      match ← r.known sc p with
      | some (.handle _) => return ← erroneous sc (.arityMismatch reflectWord 0 args.length)
      | some m => unless m.isVariable do return ← callOf r sc "" (Print.exprText 0 e) m (← args.mapM (r.expr sc))
      | none => pure ()
    let c' ← r.expr sc c
    let args ← args.mapM (r.expr sc)
    callResult r sc (← r.ty sc t) c c' args
  | .withDrops .. | .temp .. => pure e

end MojoGrimoire.Comptime
