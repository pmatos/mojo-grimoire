import MojoGrimoire.Comptime.TraitDefaults
import MojoGrimoire.Comptime.MadeStructs
import MojoGrimoire.Comptime.Questions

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
def use (r : Reader) (sc : Scope) (x : Name) (m : Meaning) : M Expr := do
  let named (n : Name) : M Expr :=
    if sc.static then erroneous sc (.valueAsType x) else pure (.call (typeValueName n) [])
  match m with
  | .value e t =>
    if t == lengthTy then outside "a number of lanes as a value"
    if t == dtypeTy then return ← runningDType r e
    if sc.static || madeImplicitly (← get).out t then pure e
    else erroneous sc (.notMaterializable t)
  | .type t => named (Print.tyText t)
  | .traits _ => named x
  | .family g => erroneous sc (.arityMismatch g 0 0)
  | .later k .. => outside s!"the constant `{k}`"
  | .dynamic => if sc.static then erroneous sc (dynamicError x) else pure (.place (.var x))
  | .held p => if sc.static then erroneous sc (dynamicError x) else pure (.place p)
  | .uncaptured => erroneous sc (.notCaptured x)
  | .nested g => outside s!"the function `{g}`"

/-- The callee that makes a value of the type `t`, with its arguments. -/
def construct (t : Ty) (args : List Expr) : Expr :=
  match t with
  | .struct s => .call s args
  | .list u => if args.isEmpty then .list t [] else .listInit u args
  | .bool => .call "Bool" args
  | .string => .call "String" args
  | .num .bool => .call NumTy.bool.name args
  | .num k => .call k.name args
  | .array .. => .call (Print.tyText t) args
  | .listIter _ (.pointer ..) => .list t args
  | t => if args.any fun e => (splitKeyword e).1.isSome then .call (Print.tyText t) args else .list t args

/-- The call with the arguments `args` of `m`, named `x`: a type creates a
value, and a function is called, both with the variables that the closures
among their arguments refer to (`hiddenArgs`). Any other value is called as one of the
running program is, so that a type with no `__call__` is an error after those
of the arguments. -/
def callOf (r : Reader) (sc : Scope) (x : Name) (m : Meaning) (args : List Expr) : M Expr := do
  let prog := (← get).out
  match m with
  | .type t =>
    let more ← match t with
      | .struct s => hiddenArgs (s ++ ".__init__")
      | _ => pure []
    pure (construct t (args ++ more))
  | .value (.place (.var g)) _ => do pure (.call g (args ++ (← hiddenArgs g)))
  | .value e t =>
    let callable : Bool := match t with
      | .struct s => isStaticType s || (findStruct prog s).any (·.methods.any (·.name == "__call__"))
      | _ => false
    pure (.callValue .unknown (← if callable then use r sc x m else pure e) args)
  | m => use r sc x m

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
    let x ← requestStruct r s params
    pure (.call x (args ++ (← hiddenArgs (x ++ ".__init__"))))
  firstOf (reject sc (.noMatchingInit (.struct s))) one (initParams sd)

/-- The functions of the program named `g`, each with its index and its
signature in brackets. -/
def candidates (g : Name) : M (List (Nat × FunDecl × CtSig)) := do
  let p := (← get).source
  let all := p.funs.zipIdx.filter fun (fd, _) => fd.name == g
  pure (all.zipIdx.map fun ((fd, i), k) => (i, fd, (signature? p (signatureKey none g k)).getD {}))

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
    let params ← bindParams r sc g sig [] brackets fun f => inferFrom sc given f >>= inferDefaults r (key i) fd.params [] args
    let x ← requestFun r i params
    pure (.call x (args ++ (← hiddenArgs x)))
  let st ← get
  let fits := (← candidates g).filter fun c => ((one c).run st) matches .ok _
  let types (c : Nat × FunDecl × CtSig) := (c.2.1.params.map (·.ty), c.2.2.params.map (·.kind))
  if let c :: cs := fits then
    if args.isEmpty && cs.any (types · == types c) then return ← erroneous sc (.ambiguousCall g)
  let call := firstOf (reject sc (.unknownVariable g)) one (← candidates g)
  let [(i, fd, sig)] ← candidates g
    | caught call fun e => erroneous sc <|
        -- None of several declarations fits.
        if e matches .arityMismatch .. | .typeMismatch .. | .unexpectedKeyword _ | .violatedConstraint .. |
          .unprovenConstraint _ then .noMatchingInit .unknown else e
  caught call fun e => do
    -- An argument that does not fit comes before a parameter without a value
    -- and before a claim that does not hold.
    let open_ (t : Ty) := (Ty.structNames t).any fun x => sig.params.any fun p => mentions p.name x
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
  let names := (← envOf s).names ++ [("Self", Meaning.type (.struct x))]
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
    requestMethod r x i (← bindParams r sc m sig names brackets fun f => inferFrom sc given f >>= inferDefaults r key ps names args)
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

/-- Whether the type `t`, as written or as declared, is one of variants, whose
subscripts are types (#2059). -/
def isVariantType (t : Ty) : Bool :=
  match writtenTy t with
  | .fn _ g _ => appliedGeneric? g == some "Variant"
  | _ => false

/-- One step of the reading of a place. -/
def placeStep (r : Reader) (sc : Scope) (p : Place) : M Place := do
  match ← r.known sc p with
  | some .dynamic => if sc.static then heldPlaceOf (← use r sc (placeRoot p) .dynamic) else pure p
  | some (.value (.place q) _) => pure q
  | some (.held q) => if sc.static then heldPlaceOf (← use r sc (placeRoot p) (.held q)) else pure q
  | some m@(.value ..) => heldPlaceOf (← use r sc "" m)
  | some (.type (.struct s)) => pure (.var s)
  | some (.type t) => pure (.var (Print.tyText t))
  | some (.traits _) => pure p
  | some m => heldPlaceOf (← use r sc (placeRoot p) m)
  | none => match p with
    | .var x => pure (.var x)
    | .field q k => pure (.field (← r.place sc q) k)
    | .index q i => do
      if (← r.known sc q) matches some (.type _) then
        return ← heldPlaceOf (← erroneous sc (.arityMismatch (placeRoot q) 0 1))
      if let some t ← typeOf sc (.place q) then
        if isVariantType t then if let some (.type u) ← typeOrTraits? r sc i then
          return .index (← r.place sc q) (typeValue u)
      pure (.index (← r.place sc q) (← indexOf sc i (← r.place sc q) (← asInt r sc i)))
    | .transferred q => pure (.transferred (← r.place sc q))
    | .deref k e => do
      let e ← r.expr sc e
      -- A loop of compile time repeats its body, and each copy has a place of its own.
      if sc.static || (← get).checking then pure (.deref k e) else heldPlaceOf e

end MojoGrimoire.Comptime
