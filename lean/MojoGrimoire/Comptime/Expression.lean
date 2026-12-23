import MojoGrimoire.Comptime.Choice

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
  | t => if args.any fun e => (splitKeyword e).1.isSome then .call (Print.tyText t) args else .list t args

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
    let params ← bindParams r sc s sig [] brackets (fun f => inferFrom sc given f >>= inferDefaults r init.1 init.2 [] args) (some (.noMatchingInit (.struct s)))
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
parameters, with `brackets` in brackets: the one that fits best, where `call` is
the text of the call (`chosenRival`). -/
def callOpen (r : Reader) (sc : Scope) (g call : Name) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  let source := (← get).source
  let key (i : Nat) := overloadName g ((source.funs.take i).countP (·.name == g))
  let filled (i : Nat) (fd : FunDecl) := filledBy source (key i) fd.params args
  let bound (i : Nat) (fd : FunDecl) (sig : CtSig) : M (List (Name × Meaning)) := do
    let given ← match filled i fd with
      | .ok given => pure given
      | .error why => reject sc (misfit g fd.params.length args.length why)
    bindParams r sc g sig [] brackets fun f => inferFrom sc given f >>= inferDefaults r (key i) fd.params [] args
  let cs ← candidates g
  let [(i, fd, sig)] := cs | do
    let rivals := cs.zipIdx.map fun ((i, fd, sig), k) => (({ index := k, key := key i, params := fd.params, sig } : Rival), i, fd)
    let of (c : Rival) := (rivals.find? (·.1.index == c.index)).map (·.2)
    let bind (c : Rival) : M (List (Name × Meaning)) := do
      let some (i, fd) := of c | reject sc (.unknownVariable g)
      bound i fd c.sig
    match ← chosenRival r sc g call (rivals.map (·.1)) [] args bind with
    | .error f => return .call f args
    | .ok c =>
      let some (i, _) := of c | reject sc (.unknownVariable g)
      return ← caught (do pure (.call (← requestFun r i (← bind c)) args)) (erroneous sc)
  caught (do pure (.call (← requestFun r i (← bound i fd sig)) args)) fun e => do
    -- An argument that does not fit comes before a parameter without a value
    -- and before a claim that does not hold.
    let open_ (t : Ty) := (Ty.structNames t).any fun x => sig.params.any fun p => Name.mentions p.name x
    let places := sig.params.countP (·.kind != .inferred)
    let fits := brackets.length ≤ sig.params.length && brackets.countP (·.1.isNone) ≤ places
    if fits && e matches .arityMismatch .. | .violatedConstraint .. | .unprovenConstraint _ | .unexpectedKeyword _ then
      if let .ok taken := filled i fd then
        for (t, a) in taken do
          if !open_ t then addExtra (.decl s!"check__v{(← get).fresh}" (← r.ty { sc with static := true } t) (some a))
          modify fun st => { st with fresh := st.fresh + 1 }
        let given := brackets.length
        if e matches .arityMismatch .. && given < sig.params.length && taken.any (open_ ·.1) then
          return ← erroneous sc (.typeMismatch (.struct g) .unknown)
    erroneous sc e

/-- The method `m` of the struct `x` of the program that a call with `args` and
`brackets` in brackets runs, by its name there, when a declaration of it has
parameters of its own; `m` itself when none has. `receiver` is the value before
the point, unless that is a type, and `call` the text of the call
(`chosenRival`). -/
def methodOpen (r : Reader) (sc : Scope) (x m call : Name) (receiver : Option Expr) (brackets : List BracketArg)
    (args : List Expr) : M Name := do
  let some (s, _) := (← get).structs.lookup x | pure m
  let some sd ← sourceStruct? s | pure m
  let p := (← get).source
  let all := (sd.methods.zipIdx.filter fun (fd, _) => fd.name == m).zipIdx.map fun ((fd, i), k) =>
    (i, fd, (signature? p (signatureKey (some s) m k)).getD {})
  if all.all fun (_, _, sig) => sig == {} then return m
  let names := [("Self", Meaning.type (.struct x))]
  let key (i : Nat) := s ++ "." ++ overloadName m ((sd.methods.take i).countP (·.name == m))
  let bound (i : Nat) (fd : FunDecl) (sig : CtSig) : M (List (Name × Meaning)) := do
    let ps := if sd.statics.contains m then fd.params else fd.params.drop 1
    -- The receiver of `S.m(…)` is an argument like any other.
    let given ← match filledBy p (key i) ps args with
      | .ok given => pure given
      | .error why => match filledBy p (key i) fd.params args with
        | .ok given => pure given
        | .error _ => reject sc (misfit m ps.length args.length why)
    bindParams r sc m sig names brackets fun f => inferFrom sc given f >>= inferDefaults r (key i) ps names args
  let [(i, fd, sig)] := all | do
    let rivals := all.zipIdx.map fun ((i, fd, sig), k) =>
      (({ index := k, key := key i, params := (withSelf s fd).params, sig } : Rival), i, fd)
    let of (c : Rival) := (rivals.find? (·.1.index == c.index)).map (·.2)
    let bind (c : Rival) : M (List (Name × Meaning)) := do
      let some (i, fd) := of c | reject sc (.unknownAttribute s m)
      bound i fd c.sig
    let receiver := if sd.statics.contains m then none else receiver
    match ← chosenRival r sc m call (rivals.map (·.1)) names (receiver.toList ++ args) bind with
    | .error m => return m
    | .ok c =>
      let some (i, _) := of c | reject sc (.unknownAttribute s m)
      return ← if c.sig == {} then pure m else do requestMethod r x i (← bind c)
  requestMethod r x i (← bound i fd sig)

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

/-- `conforms_to(t, K)` for the traits `ks`, joined by `&`. For a type parameter
whose bounds do not give the trait it is not known. -/
def conforms (t : Ty) (ks : List Name) : M Expr := do
  let parts ← ks.mapM fun k => do
    let st ← get
    let a := match t with
      | .struct a => if isArchetype st.out a then a else ""
      | _ => ""
    if a.isEmpty || (meetsBound st.out t k && !st.widened.contains (a, k)) then return .bool (meetsBound st.out t k)
    let key := s!"conforms_to({a}, {k})"
    unless st.conforms.any (·.1 == key) do set { st with conforms := (key, a, k) :: st.conforms }
    symbolFor (.other key) .bool
  match parts with
  | [] => pure (.bool true)
  | p :: ps => pure (ps.foldl (.binary .and) p)

end MojoGrimoire.Comptime
