import MojoGrimoire.Comptime.Foreign
import MojoGrimoire.Comptime.Reflection

/-!
The calls of a program, and its other expressions, with every name of
compile-time code replaced by what it stands for (`exprStep`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The call `rebind[t](e)`, if the call of `g` is one. -/
def rebindCall? (r : Reader) (sc : Scope) (g : Name) (brackets : List BracketArg) (args : List Expr) :
    M (Option Expr) := do
  if g != "rebind" || (sc.names.lookup g).isSome || !(← candidates g).isEmpty then return none
  let ([(none, t)], [e]) := (brackets, args) | reject sc (.arityMismatch g 1 args.length)
  let .type t ← r.meaning sc .unknown t | reject sc (.typeMismatch (.struct "AnyType") .unknown)
  some <$> rebound sc t (← r.expr sc e)

/-- The error of a call of the function `g`, which has no parameters in
brackets, with `brackets`. -/
def noBrackets (g : Name) (brackets : List BracketArg) : CheckError :=
  match brackets.findSome? (·.1) with
  | some x => .unexpectedKeyword x
  | none => .arityMismatch g 0 brackets.length

/-- One step of the reading of a call of the name `f`. -/
def callStep (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M Expr := do
  if f == ctValueCall then
    let [e] := args | outside "`comptime` with no value"
    return ← use sc "" (← r.meaning { sc with static := true } .unknown e)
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
  let args' := args.mapM (if takesLength f then asInt r sc else r.expr sc)
  if f.startsWith "$" || (sc.names.lookup f) matches some .dynamic then
    if sc.static && !f.startsWith "$" then return ← erroneous sc (dynamicError f)
    -- A function of the library under a name that no program can write (#1821).
    requestPlain r f
    return .call f (← args')
  let open_ (g : Name) (brackets : List BracketArg) : M (Option Expr) := do
    if (sc.names.lookup g).isSome then return none
    let p := (← get).source
    if p.structs.any (·.name == g) then
      let open_ := p.structs.any fun sd => sd.name == g && sd.init == some (closedInit g sd.replacedInits.length)
      if !open_ && (signature? p g).all (·.params.isEmpty) then return none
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
    if let some e ← rebindCall? r sc g brackets args then return e
    if let some e ← open_ g brackets then return e
    if (sc.names.lookup g).isNone && !(← candidates g).isEmpty then
      return ← erroneous sc (noBrackets g brackets)
  | none =>
    if ← callsForeign sc f then return ← foreignCall r sc [] args
    if let some e ← open_ f [] then return e
  match ← r.known sc (.var f) with
  | some (.type t) => constructed sc t (← args') construct
  | some (.value (.place (.var g)) _) => do
    requestPlain r g
    pure (.call g (← args'))
  | some (.value e (.fn ..)) => pure (.callValue .unknown e (← args'))
  | some m => do let _ ← args'; use sc f m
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
    let x ← reachStruct r sc s params
    let m' ← methodOpen r sc x m brackets args
    if m'.startsWith "$error" then return .call m' []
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
    -- Two traits of a type parameter ask for this method.
    if let some (_, _, e) := (← get).missing.find? fun (y, n, e) => y == x && n == m && e == .ambiguousCall m then
      return ← erroneous sc e
    let m' ← if generic then methodOpen r sc x m brackets args else pure m
    if m'.startsWith "$error" then return .call m' []
    callMethod r (if x.isEmpty then none else some x) m
    pure (.method q m' args)
  match ← r.known sc p with
  | some (.type t) => if isLiteralType t then return ← erroneous sc (.unknownAttribute (Print.tyText t) m)
  | _ => pure ()
  match ← r.known sc p with
  | some (.handle t) => if m == "T" then constructed sc t args construct else ask r sc t m brackets args
  | some (.fieldTypes t) => askTypes r sc t m brackets args
  | some (.family s) =>
    if s == reflectWord then erroneous sc (.arityMismatch s 1 0) else staticOpen r sc s m brackets args
  | some (.type t) =>
    match (← memberOf t m), t with
    | some k, _ => match ← force r sc k with
      | .type u => pure (construct u args)
      | .value (.place (.var g)) _ => pure (.call g args)
      | k => use sc m k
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
    let ambiguous := (← get).missing.any fun (_, n, e) => n == m && e == .ambiguousCall m
    if !generic && !ambiguous && structs.eraseDups.length < 2 then finish "" q args else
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
def methodStep (r : Reader) (sc : Scope) (p : Place) (m : Name) (args : List Expr) : M Expr :=
  match bracketed? (.var m) with
  | some (m', brackets) => do
    if vectorParameters.contains m' && !(← isOpenMethod m') then
      methodCall r sc p (← vectorCallee r sc m) [] args
    else methodCall r sc p m' brackets args
  | none => methodCall r sc p m [] args

/-- One step of the reading of an expression. -/
def exprStep (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  readOperations r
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
        if (sc.names.lookup g).isNone then
          if ← callsForeign sc g then return ← foreignCall r sc brackets args
          if g == "materialize" then
            if let [(none, e)] := brackets then
              if let .value e _ ← r.meaning { sc with static := true } .unknown e then return e
          if let some e ← rebindCall? r sc g brackets args then return e
          let p := (← get).source
          if p.structs.any (·.name == g) && (signature? p g).isSome then
            let args ← args.mapM (r.expr sc)
            return ← (markIn? args).elim (constructOpen r sc g brackets args) pure
          if (← candidates g).any fun (_, _, sig) => sig != {} then
            let args ← args.mapM (r.expr sc)
            return ← (markIn? args).elim (callOpen r sc g brackets args) pure
          unless (← candidates g).isEmpty do return ← erroneous sc (noBrackets g brackets)
      match ← r.known sc p with
      | some (.type t) => return ← constructed sc t (← args.mapM (r.expr sc)) construct
      | some (.value (.place (.var g)) _) => return .call g (← args.mapM (r.expr sc))
      | some (.handle _) => return ← erroneous sc (.arityMismatch reflectWord 0 args.length)
      | _ => pure ()
    pure (.callValue (← r.ty sc t) (← r.expr sc c) (← args.mapM (r.expr sc)))
  | .withDrops .. | .temp .. => pure e

end MojoGrimoire.Comptime
