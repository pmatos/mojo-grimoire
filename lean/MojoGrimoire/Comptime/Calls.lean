import MojoGrimoire.Comptime.Construct
import MojoGrimoire.Comptime.Foreign

/-!
The calls of a program, and its other expressions, with every name of
compile-time code replaced by what it stands for (`exprStep`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What the declarations that a call of the name `f` may run have for an argument
`*a`, or none for `String`, which writes its arguments (`spreadPacks`). -/
def nameTargets (f : Name) : M (Option (List (Option PackTarget))) := do
  if f == "String" then return none
  let own := (← candidates f).map fun (_, fd, _) => packTarget? fd.params
  let inits := ((← sourceStruct? f).map writtenInits).getD []
  pure (some (own ++ inits.map fun fd => packTarget? (fd.params.drop 1)))

/-- The type that a call of the name `f` makes a value of, if it does: a struct, or a
type of the library. -/
def isMade (f : Name) : M (Option Name) := do
  let own := (← sourceStruct? f).isSome
  pure (if own || (← candidates f).isEmpty && f.front.isUpper then some f else none)

/-- What the methods named `m` have for an argument `*a`, or none for `write`
(`spreadPacks`). -/
def methodTargets (m : Name) : M (Option (List (Option PackTarget))) := do
  if m == "write" then return none
  pure (some ((← get).source.structs.flatMap fun sd => (sd.methods.filter (·.name == m)).map fun fd =>
    packTarget? (if sd.statics.contains m then fd.params else fd.params.drop 1)))

/-- The arguments `args` of what writes text, where `a` alone is written as a tuple
is (`packText`). -/
def writtenArgs (r : Reader) (sc : Scope) (args : List Expr) : M (List Expr) := do
  let args ← spreadPacks r sc none args
  args.mapM fun e => do
    let .place q := e | pure e
    let some m ← r.known sc q | pure e
    if let some (_, es) := heldValues? m then return packText es
    let .pack p n _ := m | pure e
    -- An argument that gives no text is the error of the whole.
    pure ((← unwritable sc (packPlaces p n)).elim (packText ((packPlaces p n).map .place)) .place)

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
    return ← use sc "" (← r.meaning { sc with static := true } .unknown e)
  if f == "conforms_to" then
    if let [a, b] := args then
      if let (.type t, .traits ks) := (← r.meaning sc .unknown a, ← r.meaning sc .unknown b) then
        return ← conforms t ks
  let args' := args.mapM (if takesLength f then asInt r sc else r.expr sc)
  let e : Expr := .call f args
  if f.startsWith "$" || (sc.names.lookup f) matches some .dynamic then
    if sc.static && !f.startsWith "$" then return ← erroneous sc (dynamicError f)
    -- A function of the library under a name that no program can write (#1821).
    requestPlain r f
    return .call f (← args')
  let open_ (g : Name) (brackets : List BracketArg) : M (Option Expr) := do
    if (sc.names.lookup g).isSome then return none
    let p := (← get).source
    if p.structs.any (·.name == g) then
      if (signature? p g).isNone then return none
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
    if let some e ← open_ g brackets then return e
    if (sc.names.lookup g).isNone && !(← candidates g).isEmpty then
      return ← erroneous sc (.arityMismatch g 0 brackets.length)
  | none =>
    if ← callsForeign sc f then return ← foreignCall r sc [] args
    if let some e ← open_ f [] then return e
  match ← r.known sc (.var f) with
  | some (.type t) => constructed r sc t (Print.exprText 0 e) (← args')
  | some (.value (.place (.var g)) _) => do
    requestPlain r g
    pure (.call g (← args'))
  | some (.value e (.fn ..)) => pure (.callValue .unknown e (← args'))
  | some m => do let _ ← args'; use sc f m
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
    let x ← requestStruct r s params
    let m' ← methodOpen r sc x m call none brackets args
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
  let args ← args.mapM (r.expr sc)
  let generic ← isOpenMethod m
  let finish (x : Name) (q : Place) (args : List Expr) (isType : Bool := false) : M Expr := do
    let m' ← if generic then methodOpen r sc x m call (if isType then none else some (.place q)) brackets args else pure m
    callMethod r (if x.isEmpty then none else some x) m
    pure (.method q m' args)
  match ← r.known sc p with
  | some (.family s) => staticOpen r sc s m call brackets args
  | some (.type t) =>
    match (← memberOf t m), t with
    | some k, _ => match ← force r sc k with
      | .type u => constructed r sc u call args
      | .value (.place (.var g)) _ => pure (.call g args)
      | k => use sc m k
    | none, .struct x => do
      if m == "__init__" && generic then return ← initOpen r sc x call brackets args
      finish x (.var x) (← withTraitValues r p m (pure (some t)) args) true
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

/-- One step of the reading of a call of the method `m` of `p`. -/
def methodStep (r : Reader) (sc : Scope) (p : Place) (m : Name) (args : List Expr) : M Expr :=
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
    | some m => use sc (placeRoot p) m
    | none =>
      if (dtypeName? e).isSome && (← sourceStruct? "DType").isNone then outside "a value of `DType`"
      .place <$> r.place sc p
  | .transfer p =>
    if let .index q _ := p then
      if (← r.known sc q) matches some (.pack ..) then return ← erroneous sc (.transferFromElement p)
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
          let p := (← get).source
          if p.structs.any (·.name == g) && (signature? p g).isSome then
            let args ← args.mapM (r.expr sc)
            return ← (markIn? args).elim (constructOpen r sc g (Print.exprText 0 e) brackets args) pure
          if (← candidates g).any fun (_, _, sig) => sig != {} then
            let args ← args.mapM (r.expr sc)
            return ← (markIn? args).elim (callOpen r sc g (Print.exprText 0 e) brackets args) pure
      match ← r.known sc p with
      | some (.type t) => return ← constructed r sc t (Print.exprText 0 e) (← args.mapM (r.expr sc))
      | some (.value (.place (.var g)) _) => return .call g (← args.mapM (r.expr sc))
      | _ => pure ()
    pure (.callValue (← r.ty sc t) (← r.expr sc c) (← args.mapM (r.expr sc)))
  | .withDrops .. | .temp .. => pure e

end MojoGrimoire.Comptime
