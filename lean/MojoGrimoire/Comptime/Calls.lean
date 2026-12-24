import MojoGrimoire.Comptime.Expression
import MojoGrimoire.Comptime.Foreign

/-!
The calls of a program, and its other expressions, with every name of
compile-time code replaced by what it stands for (`exprStep`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- One step of the reading of a call of the name `f`. -/
def callStep (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M Expr := do
  if f == ctValueCall then
    let [e] := args | outside "`comptime` with no value"
    return ← use sc "" (← r.meaning { sc with static := true } .unknown e)
  if f == "conforms_to" then
    if let [a, b] := args then
      if let (.type t, .traits ks) := (← r.meaning sc .unknown a, ← r.meaning sc .unknown b) then
        return ← conforms t ks
  let args' := args.mapM (r.expr sc)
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
    if let some e ← open_ g brackets then return e
    if (sc.names.lookup g).isNone && !(← candidates g).isEmpty then
      return ← erroneous sc (.arityMismatch g 0 brackets.length)
  | none =>
    if ← callsForeign sc f then return ← foreignCall r sc [] args
    if let some e ← open_ f [] then return e
  match ← r.known sc (.var f) with
  | some (.type t) => pure (construct t (← args'))
  | some (.value (.place (.var g)) _) => do
    requestPlain r g
    pure (.call g (← args'))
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
    let params ← bindParams r sc s sig [] [] fun f => inferFrom sc given f >>= inferDefaults r key fd.params [] args
    let x := heldStruct (← requestStruct r s params)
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
  | some (.family s) => staticOpen r sc s m brackets args
  | some (.type t) =>
    match (← memberOf t m), t with
    | some k, _ => match ← force r sc k with
      | .type u => pure (construct u args)
      | .value (.place (.var g)) _ => pure (.call g args)
      | k => use sc m k
    | none, .struct x => finish x (.var (heldStruct x)) (← withTraitValues r p m (pure (some t)) args)
    | none, t => pure (.method (.var (Print.tyText t)) m args)
  | _ =>
    let q ← r.place sc p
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

/-- The copy of the struct `s` that is `Self` in the scope `sc`, when the origins
`os` are those of `Self` there: the type of a receiver and `Self` name it with
no other argument (#1822). -/
def ownCopy? (st : State) (sc : Scope) (s : Name) (os : List HeldOrigin) : Option Name := do
  let .type (.struct x) ← sc.names.lookup "Self" | none
  let (b, _) ← st.structs.lookup (heldStruct x)
  guard (b == s && os.all fun (_, o) => o.places.any fun p => (originName? p.root).any (·.startsWith "Self."))
  return x

/-- One step of the reading of an expression. -/
def exprStep (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  match e with
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => pure e
  | .place p =>
    if ← callsForeign sc ((bracketed? p).elim (placeRoot p) (·.1)) then outside "a C function as a value"
    match ← r.known sc p with
    | some m => use sc (placeRoot p) m
    | none => .place <$> r.place sc p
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
    pure (.binary op (← r.expr sc a) (← r.expr sc b))
  | .list t@(.struct s) [.call f args] =>
    let (b, os) := heldParts s
    if os.isEmpty || b != f then return .list (← r.ty sc t) [← r.expr sc (.call f args)]
    if let some x := ownCopy? (← get) sc b os then
      return .list (.struct (withOrigins x os)) [.call (heldStruct x) (← args.mapM (r.expr sc))]
    -- The brackets that the call leaves open get their values from its arguments.
    match ← r.expr sc (.call f args) with
    | .call x args => pure (.list (.struct (heldName x os)) [.call x args])
    | .list (.struct x) [.call b args] => pure (.list (.struct (withOrigins x os)) [.call b args])
    | e => pure (.list (← r.ty sc t) [e])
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
            return ← (markIn? args).elim (constructOpen r sc g brackets args) pure
          if (← candidates g).any fun (_, _, sig) => sig != {} then
            let args ← args.mapM (r.expr sc)
            return ← (markIn? args).elim (callOpen r sc g brackets args) pure
      match ← r.known sc p with
      | some (.type t) => return construct t (← args.mapM (r.expr sc))
      | some (.value (.place (.var g)) _) => return .call g (← args.mapM (r.expr sc))
      | _ => pure ()
    pure (.callValue (← r.ty sc t) (← r.expr sc c) (← args.mapM (r.expr sc)))
  | .withDrops .. | .temp .. => pure e

end MojoGrimoire.Comptime
