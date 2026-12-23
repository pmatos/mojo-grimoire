import MojoGrimoire.Comptime.Arguments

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

/-- Whether a value of the type `t` is made from a constant wherever the
constant is used. -/
def madeImplicitly (prog : Program) : Ty → Bool
  | .list _ | .array .. | .listIter .. => false
  | .struct s => match findStruct prog s with
    | some sd => sd.copying == .implicit
    | none => match writtenTy (.struct s) with
      | .fn ps _ _ => ps.toList.all fun (_, _, t) => !(t matches .list _ | .array ..)
      | _ => true
  | .fn ps r _ => (appliedGeneric? r).isNone || ps.toList.all fun (_, _, t) => match t with
    | .list _ | .array .. => false
    | .struct s => (findStruct prog s).all (·.copying == .implicit)
    | _ => true
  | _ => true

/-- The expression that a use of `m`, named `x`, is in the scope `sc`. A
constant that holds a type or a trait stands for its name. -/
def use (sc : Scope) (x : Name) (m : Meaning) : M Expr := do
  let named (n : Name) : M Expr :=
    if sc.static then erroneous sc (.valueAsType x) else pure (.call (typeValueName n) [])
  match m with
  | .value e t =>
    if sc.static || madeImplicitly (← get).out t then pure e
    else erroneous sc (.notMaterializable t)
  | .type t => named (Print.tyText t)
  | .traits _ => named x
  | .family g => erroneous sc (.arityMismatch g 0 0)
  | .later k .. => outside s!"the constant `{k}`"
  | .dynamic => if sc.static then erroneous sc (dynamicError x) else pure (.place (.var x))

/-- The callee that makes a value of the type `t`, with its arguments. -/
def construct (t : Ty) (args : List Expr) : Expr :=
  match t with
  | .struct s => .call s args
  | .list u => if args.isEmpty then .list t [] else .listInit u args
  | .bool => .call "Bool" args
  | .string => .call "String" args
  | .num .bool => .call NumTy.bool.name args
  | .num k => .call k.name args
  | t => .list t args

/-- The initializers of the struct `s` as written, by their names in
`Program.defaults` with their parameters: its fields for the one that
`@fieldwise_init` gives. -/
def initParams (sd : StructDecl) : List (Name × List Param) :=
  let inits := (sd.earlierInits ++ sd.init.toList).zipIdx
  (if sd.fieldwiseInit then [("", sd.fields.map fun (f, t) => ⟨.read, f, t⟩)] else []) ++
    inits.map fun (fd, i) => (overloadName (sd.name ++ ".__init__") i, fd.params)

/-- Tries each of the readings `xs` in order, and gives the first that is not
rejected, or the error of the last. -/
def firstOf {α β : Type} (other : M β) (f : α → M β) : List α → M β
  | [] => other
  | [a] => f a
  | a :: as => do
    let st ← get
    match (f a).run st with
    | .ok (b, st) => set st; pure b
    | .error (.rejected _) => firstOf other f as
    | .error e => throw e

/-- Creates a value of the struct `s`, which has parameters, with the
arguments `args`: those that the brackets `brackets` leave open come from the
arguments of the call. -/
def constructOpen (r : Reader) (sc : Scope) (s : Name) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  let sig := (signature? (← get).source s).getD {}
  let source := (← get).source
  let one (init : Name × List Param) : M Expr := do
    let .ok given := filledBy source init.1 init.2 args | reject sc (.noMatchingInit (.struct s))
    let params ← bindParams r sc s sig [] brackets (inferFrom sc given) (some (.noMatchingInit (.struct s)))
    pure (.call (← requestStruct r s params) args)
  firstOf (reject sc (.noMatchingInit (.struct s))) one (initParams sd)

/-- The functions of the program named `g`, each with its index and its
signature in brackets. -/
def candidates (g : Name) : M (List (Nat × FunDecl × CtSig)) := do
  let p := (← get).source
  let all := p.funs.zipIdx.filter fun (fd, _) => fd.name == g
  pure (all.zipIdx.map fun ((fd, i), k) => (i, fd, (signature? p (signatureKey none g k)).getD {}))

/-- Whether the text `s` of a type names the parameter `x`. -/
def Name.mentions (x s : Name) : Bool :=
  (s.splitToList fun c => !(c.isAlphanum || c == '_')).contains x

/-- Calls the function `g` of the program, one of whose declarations has
parameters, with `brackets` in brackets. -/
def callOpen (r : Reader) (sc : Scope) (g : Name) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  let source := (← get).source
  let filled (i : Nat) (fd : FunDecl) :=
    filledBy source (overloadName g ((source.funs.take i).countP (·.name == g))) fd.params args
  let one (c : Nat × FunDecl × CtSig) : M Expr := do
    let (i, fd, sig) := c
    let given ← match filled i fd with
      | .ok given => pure given
      | .error why => reject sc (misfit g fd.params.length args.length why)
    let params ← bindParams r sc g sig [] brackets (inferFrom sc given)
    pure (.call (← requestFun r i params) args)
  let st ← get
  let fits := (← candidates g).filter fun c => ((one c).run st) matches .ok _
  let types (c : Nat × FunDecl × CtSig) := (c.2.1.params.map (·.ty), c.2.2.params.map (·.kind))
  if let c :: cs := fits then
    if args.isEmpty && cs.any (types · == types c) then return ← erroneous sc (.ambiguousCall g)
  let call := firstOf (reject sc (.unknownVariable g)) one (← candidates g)
  let [(i, fd, sig)] ← candidates g | call
  caught call fun e => do
    -- An argument that does not fit comes before a parameter without a value
    -- and before a claim that does not hold.
    let ps := (fd.params.filter (·.conv != .out)).map (·.ty)
    let open_ (t : Ty) := (Ty.structNames t).any fun x => sig.params.any fun p => Name.mentions p.name x
    if brackets.length ≤ sig.params.length && e matches .arityMismatch .. | .violatedConstraint .. | .unprovenConstraint _ | .unexpectedKeyword _ then
      if let .ok filled := filled i fd then
        for (t, a) in filled do
          if !open_ t then addExtra (.decl s!"check__v{(← get).fresh}" (← r.ty { sc with static := true } t) (some a))
          modify fun st => { st with fresh := st.fresh + 1 }
        let given := brackets.length
        if e matches .arityMismatch .. && given < sig.params.length && ps.any open_ then
          return ← erroneous sc (.typeMismatch (.struct g) .unknown)
    erroneous sc e

/-- The method `m` of the struct `x` of the program that has parameters of its
own, called with `args` and `brackets` in brackets, by its name there; `m`
itself when it has none. -/
def methodOpen (r : Reader) (sc : Scope) (x m : Name) (brackets : List BracketArg) (args : List Expr) :
    M Name := do
  let some (s, _) := (← get).structs.lookup x | pure m
  let some sd ← sourceStruct? s | pure m
  let p := (← get).source
  let all := (sd.methods.zipIdx.filter fun (fd, _) => fd.name == m).zipIdx.map fun ((fd, i), k) =>
    (i, fd, (signature? p (signatureKey (some s) m k)).getD {})
  if all.all fun (_, _, sig) => sig == {} then return m
  let names := [("Self", Meaning.type (.struct x))]
  let one (c : Nat × FunDecl × CtSig) : M Name := do
    let (i, fd, sig) := c
    let ps := if sd.statics.contains m then fd.params else fd.params.drop 1
    let key := s ++ "." ++ overloadName m ((sd.methods.take i).countP (·.name == m))
    -- The receiver of `S.m(…)` is an argument like any other.
    let given ← match filledBy p key ps args with
      | .ok given => pure given
      | .error why => match filledBy p key fd.params args with
        | .ok given => pure given
        | .error _ => reject sc (misfit m ps.length args.length why)
    requestMethod r x i (← bindParams r sc m sig names brackets (inferFrom sc given))
  firstOf (pure m) one all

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
  | some m@(.value ..) => heldPlaceOf (← use sc "" m)
  | some (.type (.struct s)) => pure (.var s)
  | some (.type t) => pure (.var (Print.tyText t))
  | some (.traits _) => pure p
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
    if g == "materialize" then
      if let [(none, e)] := brackets then
        if let .value e _ ← r.meaning { sc with static := true } .unknown e then return e
    if let some e ← open_ g brackets then return e
    if (sc.names.lookup g).isNone && !(← candidates g).isEmpty then
      return ← erroneous sc (.arityMismatch g 0 brackets.length)
  | none => if let some e ← open_ f [] then return e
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
    let params ← bindParams r sc s sig [] [] (inferFrom sc given)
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
  let finish (x : Name) (q : Place) : M Expr := do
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
    | none, .struct x => finish x (.var x)
    | none, t => pure (.method (.var (Print.tyText t)) m args)
  | _ =>
    let q ← r.place sc p
    -- The type of `q` matters where several methods have the name.
    let structs := ((← get).uncalled.filter (·.2.1 == m)).map (·.1)
    if !generic && structs.eraseDups.length < 2 then finish "" q else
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
