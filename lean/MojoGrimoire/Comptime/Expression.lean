import MojoGrimoire.Comptime.TraitDefaults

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

/-- The expression that a use of `m`, named `x`, is in the scope `sc`. -/
def use (sc : Scope) (x : Name) (m : Meaning) : M Expr := do
  match m with
  | .value e t =>
    if sc.static || madeImplicitly (← get).out t then pure e
    else erroneous sc (.notMaterializable t)
  | .type _ | .traits _ => erroneous sc (.valueAsType x)
  | .family g => erroneous sc (.arityMismatch g 0 0)
  | .handle _ | .question .. | .fieldTypes _ => erroneous sc (.valueAsType x)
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
  -- A constant of the struct that is a parameter stands for this.
  let parameter (t : Ty) : Ty := match t with
    | .struct x => match source.constants.find? fun c => c.owner == some s && x == "Self." ++ c.name && c.sig.params.isEmpty with
      | some { value := some (.place (.field (.var "Self") y)), .. } => .struct ("Self." ++ y)
      | _ => t
    | t => t
  let one (init : Name × List Param) : M Expr := do
    let .ok given := filledBy source init.1 init.2 args | reject sc (.noMatchingInit (.struct s))
    let given := given.map fun (t, e) => (parameter t, e)
    let params ← bindParams r sc s sig [] brackets (fun f => inferFrom sc given f >>= inferDefaults r init.1 init.2 [] args) (some (.noMatchingInit (.struct s)))
    let x ← reachStruct r sc s params
    -- An initializer whose `where` does not hold is none.
    let earlier := ((initParams sd).filter (!·.1.isEmpty)).findIdx (·.1 == init.1)
    let own := if init.1.isEmpty then none else signature? source (signatureKey (some s) "__init__" earlier)
    if let some c := own.bind (·.claims.head?) then
      let (b, _) ← told r { names := [("Self", .type (.struct x))], within := declScope x, facts := sc.facts } c
      unless b == some true do reject sc (.noMatchingInit (.struct s))
    -- The initializers with parameters of their own that the call fits.
    for k in List.range sd.replacedInits.length do
      if let some own := openInit? source sd k then
        let some fd := sd.replacedInits[k]? | continue
        let key := (initParams sd).filter (!·.1.isEmpty) |>.find? (·.2 == fd.params) |>.elim "" (·.1)
        if let .ok given := filledBy source key fd.params args then
          let self := [("Self", Meaning.type (.struct x))]
          let bound := bindParams r sc s own self [] (inferFrom sc given)
          if let .ok (params, st) := bound.run (← get) then
            set st
            requestInit r x k params
    pure (.call x args)
  let made := firstOf (reject sc (.noMatchingInit (.struct s))) one (initParams sd)
  -- Without brackets, a `where` that does not hold leaves no initializer.
  if !brackets.isEmpty then return ← made
  caught made fun e => reject sc (if e matches .violatedConstraint .. then .noMatchingInit (.struct s) else e)

/-- The functions of the program named `g`, each with its index and its
signature in brackets. -/
def candidates (g : Name) : M (List (Nat × FunDecl × CtSig)) := do
  let p := (← get).source
  let all := p.funs.zipIdx.filter fun (fd, _) => fd.name == g
  pure (all.zipIdx.map fun ((fd, i), k) => (i, fd, (signature? p (signatureKey none g k)).getD {}))

/-- Whether the text `s` of a type names the parameter `x`. -/
def Name.mentions (x s : Name) : Bool :=
  (s.splitToList fun c => !(c.isAlphanum || c == '_')).contains x

/-- What the argument `e` of the type `t`, if that is known, costs the parameter
`p` of a function that a call may take. `open_` tells that the type of `p` names
a parameter in brackets (`tests/sweep/variadic-overloads/README.md`). -/
def argumentCost (p : Param) (open_ : Bool) (t : Option Ty) (e : Expr) : Nat :=
  let number := t.any fun t => t matches .num _ | .bool
  let isPlace := e matches .place _
  let literal := e matches .int _ | .num _ | .bool _ | .str _
  if p.conv == .owned then if isPlace then (if number then 3 else 2) else if literal then 1 else 0
  else if open_ || p.conv != .read then if isPlace && !number then 0 else 1
  else if isPlace || number || literal then 0 else 1

/-- Whether `a` comes before `b` in the order of lists. -/
def costsLess (a b : List Nat) : Bool := decide (a < b)

/-- The error of a call of `g`, whose parameters in brackets are `sig`, where `e`
is what is wrong with these and the call fills the parameters `filled`: an
argument that does not fit comes before a parameter without a value and
before a claim that does not hold. -/
def argumentFirst (r : Reader) (sc : Scope) (g : Name) (sig : CtSig) (brackets : List BracketArg)
    (filled : List (Ty × Expr)) (e : CheckError) : M CheckError := do
  let open_ (t : Ty) := (Ty.structNames t).any fun x => sig.params.any fun p => Name.mentions p.name x
  let places := sig.params.countP (·.kind != .inferred)
  let fits := brackets.length ≤ sig.params.length && brackets.countP (·.1.isNone) ≤ places
  unless fits && e matches .arityMismatch .. | .violatedConstraint .. | .unprovenConstraint _ | .unexpectedKeyword _ do
    return e
  for (t, a) in filled do
    if !open_ t then addExtra (.decl s!"check__v{(← get).fresh}" (← r.ty { sc with static := true } t) (some a))
    modify fun st => { st with fresh := st.fresh + 1 }
  if e matches .arityMismatch .. then
    -- The type of an argument may name one that nothing gives a value.
    let .ok given := assignArgs g sig.params brackets | return e
    let left := (given.filter fun (p, es) => es.isEmpty && p.default.isNone).map (·.1.name)
    let .ok (found, _) := (inferFrom sc filled { names := left }).run (← get) | return e
    let lost := left.filter fun x => (found.got.lookup x).isNone
    if filled.any fun (t, _) => (Ty.structNames t).any fun x => lost.any (Name.mentions · x) then
      return .typeMismatch (.struct g) .unknown
  pure e

/-- Calls the function `g` of the program, one of whose declarations has
parameters, with `brackets` in brackets. -/
def callOpen (r : Reader) (sc : Scope) (g : Name) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  let source := (← get).source
  let key (i : Nat) := overloadName g ((source.funs.take i).countP (·.name == g))
  let filled (i : Nat) (fd : FunDecl) := filledBy source (key i) fd.params args
  let one (c : Nat × FunDecl × CtSig) : M Expr := do
    let (i, fd, sig) := c
    let given ← match filled i fd with
      | .ok given => pure given
      | .error why => reject sc (misfit g fd.params.length args.length why)
    let params ← bindParams r sc g sig [] brackets (fun f => inferFrom sc given f >>= inferDefaults r (key i) fd.params [] args) (ps := fd.params)
    pure (.call (← requestFun r i params) args)
  let st ← get
  let fits := (← candidates g).filter fun c => ((one c).run st) matches .ok _
  let types (c : Nat × FunDecl × CtSig) := (c.2.1.params.map (·.ty), c.2.2.params.map (·.kind))
  if let c :: cs := fits then
    if args.isEmpty && cs.any (types · == types c) then return ← erroneous sc (.ambiguousCall g)
  -- Of several that fit, the one with the fewest conversions is called, then
  -- the one whose parameters cost the least, then the one with the fewest.
  let costed ← fits.mapM fun c@(i, fd, sig) => do
    let isOpen (t : Ty) := (Ty.structNames t).any fun x => sig.params.any fun p => Name.mentions p.name x
    let given := ((boundParams source (key i) fd.params args).toOption).getD []
    let costs ← given.mapM fun (p, e) => do
      let t ← typeOf sc e
      let same := isOpen p.ty || t.all fun t => settledTy t == p.ty
      pure (if same then 0 else 1, argumentCost p (isOpen p.ty) t e)
    let refs := fd.params.countP fun p => p.conv == .ref || p.conv == .mutable
    pure ([(costs.map (·.1)).sum, (costs.map (·.2)).sum, sig.params.length + refs], c)
  let best := costed.foldl (init := none) fun best c => match best with
    | some b => if costsLess c.1 (Prod.fst b) then some c else some b
    | none => some c
  let tried ← match best with
    | some c => if fits.length > 1 then pure [c.2] else candidates g
    | none => candidates g
  let call := firstOf (reject sc (.unknownVariable g)) one tried
  let [(i, fd, sig)] ← candidates g | call
  caught call fun e => do
    erroneous sc (← argumentFirst r sc g sig brackets ((filled i fd).toOption.getD []) e)

/-- The method `m` of the struct `x` of the program that has parameters of its
own or a `where`, called with `args` and `brackets` in brackets, by its name
there; `m` itself when it has none. Of several that differ in their `where`
alone, the one whose condition holds is called. An error is marked by the
name (`marked`). -/
def methodOpen (r : Reader) (sc : Scope) (x m : Name) (brackets : List BracketArg) (args : List Expr) :
    M Name := do
  let some (s, _) := (← get).structs.lookup x | pure m
  let some sd ← instanceDecl? x s | pure m
  let p := (← get).source
  let all := (sd.methods.zipIdx.filter fun (fd, _) => fd.name == m).zipIdx.map fun ((fd, i), k) =>
    (i, fd, (signature? p (signatureKey (some s) m k)).getD {})
  if all.all fun (_, _, sig) => sig == {} then return m
  let names := [("Self", Meaning.type (.struct x))]
  let after (fd : FunDecl) := if sd.statics.contains m then fd.params else fd.params.drop 1
  let key (i : Nat) := s ++ "." ++ overloadName m ((sd.methods.take i).countP (·.name == m))
  let filled (i : Nat) (fd : FunDecl) : Except Misbinding (List (Ty × Expr)) :=
    -- The receiver of `S.m(…)` is an argument like any other.
    match filledBy p (key i) (after fd) args, filledBy p (key i) fd.params args with
    | .error _, .ok given | .ok given, _ => .ok given
    | .error why, _ => .error why
  let one (c : Nat × FunDecl × CtSig) : M Name := do
    let (i, fd, sig) := c
    let ps := after fd
    let given ← match filled i fd with
      | .ok given => pure given
      | .error why => reject sc (misfit m ps.length args.length why)
    if sig == {} && brackets.isEmpty then return m
    requestMethod r x i (← bindParams r sc m sig names brackets (fun f => inferFrom sc given f >>= inferDefaults r (key i) ps names args) (ps := ps))
  if all.any fun (_, _, sig) => sig.params.isEmpty && !sig.claims.isEmpty then
    let st ← get
    let fits := all.filter fun c => ((one c).run st) matches .ok _
    let types (c : Nat × FunDecl × CtSig) := (c.2.1.params.map (·.ty), c.2.2.params.length)
    match fits, all with
    | c :: cs, _ => if cs.any (types · == types c) then reject sc (.ambiguousCall m)
    | [], [c@(i, fd, _)] =>
      -- An argument that does not fit comes before a `where` that does not hold.
      return ← caught (one c) fun e => do
        if let .ok given := filled i fd then
          for (t, a) in given do
            addExtra (.decl s!"check__v{(← get).fresh}" (← r.ty { sc with names, static := true } t) (some a))
            modify fun st => { st with fresh := st.fresh + 1 }
        marked e
    | [], _ => if all.any fun (i, fd, _) => (filled i fd) matches .ok _ then reject sc (.noMatchingMethod m)
  match all with
  | [c@(i, fd, sig)] =>
    caught (one c) fun e => do
      marked (← argumentFirst r { sc with names } m sig brackets ((filled i fd).toOption.getD []) e)
  | _ =>
    -- A call that fills the parameters after the receiver comes first.
    let (own, others) := all.partition fun (i, fd, _) =>
      (filledBy p (key i) (after fd) args) matches .ok _
    firstOf (pure m) one (own ++ others)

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
  let parts ← (ks.flatMap namedTraits).mapM fun k => do
    let some us := traitParts k 64 t | pure [Expr.bool false]
    us.mapM fun t => do
      let st ← get
      let a := match t with
        | .struct a => a
        | _ => ""
      if let some (_, _, _, e) := st.conforms.find? fun (b, l, _) => a == b && k == l then return e
      if !isArchetype st.out a || meetsBound st.out t k then return .bool (meetsBound st.out t k)
      let key := s!"conforms_to({a}, {k})"
      let e ← symbolFor (.other key) .bool
      modify fun st => { st with conforms := (a, k, .fact key, e) :: st.conforms }
      pure e
  match parts.flatten with
  | [] => pure (.bool true)
  | p :: ps => pure (ps.foldl (.binary .and) p)

/-- The size of an array that is the value of `e`, which is not known: a number
that no array of the program has, the same for equal values. -/
def sizeOf (e : Expr) : M Nat := do
  let st ← get
  unless st.checking do outside "the size of an array"
  let key := (norm st.table false e).key
  if let some k := st.sizes.lookup key then return k
  let k := 10 ^ 15 + st.sizes.length
  set { st with sizes := (key, k) :: st.sizes }
  pure k

end MojoGrimoire.Comptime
