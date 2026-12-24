import MojoGrimoire.Comptime.Expression
import MojoGrimoire.Comptime.Foreign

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
  unless [t, u].all (· matches .num _ | .bool) do outside "`rebind` of a value that is no number"
  if t == u then return some x
  let st ← get
  unless st.isOpenType t || st.isOpenType u do return some (← erroneous sc (.typeMismatch t u))
  addExtra (.discard x)
  some <$> symbolFor (.other s!"rebind[{Print.tyText t}]({(norm st.table false x).key})") t

/-- The place that a callee is without the brackets at its end, and the
arguments in each of these. -/
def calleeParts : Place → Place × List (List BracketArg)
  | .var x => let (h, lists) := splitText x; (.var h, lists)
  | .index p i => let (h, lists) := calleeParts p; (h, lists ++ [[(none, i)]])
  | .deref _ (.method p "__getitem__" []) => let (h, lists) := calleeParts p; (h, lists ++ [[]])
  | p => (p, [])

/-- The declaration with open parameters that the callee `p` names, and the
arguments in its last brackets, if it names one: a struct or a function with
parameters, or a constant that stands for one or has some of its own. -/
def openCallee (r : Reader) (sc : Scope) (p : Place) : M (Option (Meaning × List BracketArg)) := do
  let (h, lists) := calleeParts p
  let source := (← get).source
  let asOpen (m : Option Meaning) : M (Option Meaning) := do
    match ← m.mapM (force r sc) with
    | some m@(.family ..) => pure (some m)
    | some (.type _) => if lists.isEmpty then pure none else reject sc (.arityMismatch "" 0 1)
    | _ => pure none
  let head ← match h with
    | .var g => do
      if let some m := sc.names.lookup g then asOpen m else
      if source.structs.any (·.name == g) then
        pure (if (signature? source g).isNone then none else some (.family g [] [])) else
      let cs ← candidates g
      if !cs.isEmpty then pure (if cs.all fun (_, _, sig) => sig == {} then none else some (.family g [] [])) else
      if lists.any (·.any (isOpen ·)) && (libraryParams? source g).isSome then pure (some (.family g [] [])) else
      if g.contains '.' then asOpen (← r.known sc h) else asOpen (← constantOf none "" [] g)
    | h => asOpen (← r.known sc h)
  let some head := head | return none
  match ← lists.dropLast.foldlM (applied r sc) head with
  | m@(.family ..) => pure (some (m, lists.getLast?.getD []))
  | _ => reject sc (.arityMismatch "" 0 1)

/-- What the arguments `args` of a call of the constant `c` tell of its
parameters, when its value is a struct: what they tell of those of the struct,
by the initializer that they fit. -/
def inferThrough (r : Reader) (sc : Scope) (c : CtConst) (start : Start) (args : List Expr) (f : Found) :
    M Found := do
  let own : Scope := { names := start.1, within := declScope (constantKey c) }
  let some (.struct s) := c.value.bind writtenType? | return f
  let some (g, sig, _, pairs) ← appliedOf r own s | return f
  let some sd ← sourceStruct? g | return f
  for init in initParams sd do
    if let .ok given := filledBy (← get).source init.1 init.2 args then
      let found ← inferFrom r sc (structScope g) given { names := sig.params.map (·.name) }
      if !found.got.isEmpty then
        return ← pairs.foldlM (init := f) fun f (q, e) => match found.got.lookup q with
          | some m => matchArg r own 100 e m f
          | none => pure f
  return f

/-- Calls the open declaration `m` with `brackets` in brackets and the
arguments `args`, which tell what stays open. A constant with parameters is
what it stands for. -/
def callFamily (r : Reader) (sc : Scope) : Nat → Meaning → List BracketArg → List Expr → M Expr
  | 0, _, _, _ => outside "constants too deeply nested"
  | n + 1, m, brackets, args => do
    let .family g given closed := m | outside "a call of what is not open"
    let start : Start := (given, closed)
    let source := (← get).source
    if source.structs.any (·.name == g) then return ← constructOpen r sc g start brackets args
    if let some ps := libraryParams? source g then
      if given.isEmpty && closed.isEmpty && brackets.isEmpty then return .call g args
      -- The first value tells the type of the lanes of a vector, and none how many there are.
      let infer (f : Found) : M Found := do
        let some a := args.head? | return f
        let some v := (← typeOf sc a).bind (·.vector?) | return f
        return f.add "dtype" (.value ((← get).dtypeOf v.lane) dtypeTy)
      let params ← bindParams r sc g { params := ps } [] brackets infer (some (.noMatchingInit (.struct g))) start
      return construct (← libraryWith g params) args
    let some c := constantAt? source g | callOpen r sc g start brackets args
    let isType := (c.value.bind writtenType?).isSome
    let params ← bindParams r sc g c.sig (namesAround c.sig start) brackets (inferThrough r sc c start args)
      (if isType then some (.noMatchingInit (.struct g)) else none) start
    match ← constantWith r sc c start params with
    | .type t => pure (construct t args)
    | .value (.place (.var g)) _ => do
      requestPlain r g
      pure (.call g args)
    | .value e (.fn ..) => pure (.callValue .unknown e args)
    | m@(.family ..) => callFamily r sc n m [] args
    | m => use r sc g m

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
  let args' := args.mapM (if takesLength f then asInt r sc else r.expr sc)
  if f.startsWith "$" || (sc.names.lookup f) matches some .dynamic then
    if sc.static && !f.startsWith "$" then return ← erroneous sc (dynamicError f)
    -- A function of the library under a name that no program can write (#1821).
    requestPlain r f
    return .call f (← args')
  let open_ : M (Option Expr) := do
    let some (m, brackets) ← openCallee r sc (.var f) | return none
    let args ← args'
    return some (← (markIn? args).elim (callFamily r sc 100 m brackets args) pure)
  match bracketed? (.var f) with
  | some (g, brackets) =>
    if ← callsForeign sc g then return ← foreignCall r sc brackets args
    if g == "materialize" then
      if let [(none, e)] := brackets then
        if let .value e _ ← r.meaning { sc with static := true } .unknown e then return e
    if let some e ← rebound? r sc g brackets args then return e
    if let some e ← open_ then return e
    if (sc.names.lookup g).isNone && !(← candidates g).isEmpty then
      return ← erroneous sc (.arityMismatch g 0 brackets.length)
  | none =>
    if ← callsForeign sc f then return ← foreignCall r sc [] args
    if let some e ← open_ then return e
  match ← r.known sc (.var f) with
  | some (.type t) => pure (construct t (← args'))
  | some (.value (.place (.var g)) _) => do
    requestPlain r g
    pure (.call g (← args'))
  | some (.value e (.fn ..)) => pure (.callValue .unknown e (← args'))
  | some m => do let _ ← args'; use r sc f m
  | none => pure (.call (← vectorCallee r sc f) (← args'))

/-- Calls the static method `m` of the struct `s`, whose own parameters the
arguments `args` give: `Box.make(4)`. -/
def staticOpen (r : Reader) (sc : Scope) (s : Name) (start : Start) (m : Name) (brackets : List BracketArg) (args : List Expr) :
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
    let x ← requestStruct r s params
    let m' ← methodOpen r sc x m brackets args
    callMethod r (some x) m
    pure (.method (.var x) m' args)
  firstOf (reject sc (.unknownAttribute s m)) one (sd.methods.filter (·.name == m))

/-- Reads a call of the method `m` of `p` with `brackets` after its name. A
member of a type that is a type itself creates a value: `Self.T()`. -/
def methodCall (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets : List BracketArg)
    (args : List Expr) : M Expr := do
  let args ← args.mapM (r.expr sc)
  let source := (← get).source
  let generic := source.structs.any fun sd =>
    (signature? source (sd.name ++ "." ++ m)).isSome || (signature? source (sd.name ++ "." ++ m ++ "#1")).isSome
  let finish (x : Name) (q : Place) (args : List Expr) : M Expr := do
    let m' ← if generic then methodOpen r sc x m brackets args else pure m
    callMethod r (if x.isEmpty then none else some x) m
    pure (.method q m' args)
  match ← r.known sc p with
  | some (.family s given closed) => staticOpen r sc s (given, closed) m brackets args
  | some (.type t) =>
    match (← memberOf t m), t with
    | some k, _ => match ← force r sc k with
      | .type u => pure (construct u args)
      | .value (.place (.var g)) _ => pure (.call g args)
      | k@(.family ..) => callFamily r sc 100 k brackets args
      | k => use r sc m k
    | none, .struct x => finish x (.var x) (← withTraitValues r p m (pure (some t)) args)
    | none, t => pure (.method (.var (Print.tyText t)) m args)
  | _ =>
    let q ← r.place sc p
    if (← get).checking && ["join", "interleave", "split", "deinterleave"].contains m then
      if ((← typeOf sc (.place q)).bind Ty.lanes?).any (·.isOpen) then
        outside "a vector of twice or half an unknown number of lanes"
    let args ← withTraitValues r p m (typeOf sc (.place q)) args
    -- The type of `q` matters where several methods have the name.
    let structs := ((← get).uncalled.filter (·.2.1 == m)).map (·.1)
    if !generic && structs.eraseDups.length < 2 then finish "" q args else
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
  match e with
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => pure e
  | .place p =>
    if ← callsForeign sc ((bracketed? p).elim (placeRoot p) (·.1)) then outside "a C function as a value"
    match ← r.known sc p with
    | some m => use r sc (placeRoot p) m
    | none =>
      if let some k := dtypeName? e then
        if (← sourceStruct? "DType").isNone then return ← runningDType r (← dtypeMember sc k)
      .place <$> r.place sc p
  | .transfer p =>
    match ← r.known sc p with
    | some .dynamic | none => .transfer <$> r.place sc p
    | some _ => erroneous sc (.transferFromConstant p)
  | .copy p => .copy <$> r.place sc p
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
        if (sc.names.lookup g).isNone then
          if ← callsForeign sc g then return ← foreignCall r sc brackets args
          if g == "materialize" then
            if let [(none, e)] := brackets then
              if let .value e _ ← r.meaning { sc with static := true } .unknown e then return e
          if let some e ← rebound? r sc g brackets args then return e
      if let some (m, brackets) ← openCallee r sc p then
        let args ← args.mapM (r.expr sc)
        return ← (markIn? args).elim (callFamily r sc 100 m brackets args) pure
      match ← r.known sc p with
      | some (.type t) => return construct t (← args.mapM (r.expr sc))
      | some (.value (.place (.var g)) _) => return .call g (← args.mapM (r.expr sc))
      | _ => pure ()
    pure (.callValue (← r.ty sc t) (← r.expr sc c) (← args.mapM (r.expr sc)))
  | .withDrops .. | .temp .. => pure e

end MojoGrimoire.Comptime
