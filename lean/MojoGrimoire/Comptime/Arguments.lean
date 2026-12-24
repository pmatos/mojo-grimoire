import MojoGrimoire.Comptime.Grant
import MojoGrimoire.Comptime.MadeStructs
import MojoGrimoire.Comptime.FunctionTraits
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Check.Binding
import MojoGrimoire.Comptime.Packs

/-!
The values of parameters in brackets: given in brackets, or else inferred
from the types of the arguments of the call, or else a default value.

Nothing is solved: `Array[T, n]` as the type of an argument gives `n`, and
`P[n + 1]` gives none. A value converts to the type of its parameter as an
argument of a call does, and a type must meet the bounds of its parameter
(`tests/sweep/comptime-params/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What inference knows: the parameters that are open, and the values found
for them. An argument tells the number of lanes of its type only to the parameters
`lengths`, and it is a `misfit` when its number of lanes stays open after it. -/
structure Found where
  names : List Name
  lengths : List Name := []
  misfit : Bool := false
  got : List (Name × Meaning) := []

/-- `m` as the value of the parameter `x`, unless it is not open or has one. -/
def Found.add (f : Found) (x : Name) (m : Meaning) : Found :=
  if f.names.contains x && (f.got.lookup x).isNone then { f with got := f.got ++ [(x, m)] } else f

/-- `t` as the type of one more argument for `*a: *x`, unless `x` is not open. -/
def Found.addToPack (f : Found) (x : Name) (t : Ty) : Found :=
  if !f.names.contains x then f else
  let ts := match f.got.lookup x with
    | some (.types _ ts _) => ts
    | _ => []
  { f with got := f.got.filter (·.1 != x) ++ [(x, .types x (ts ++ [t]) [])] }

/-- The parameter that the name `x` in the type of an argument is: `n`, or
`Self.n` in a struct. -/
def paramName (x : Name) : Name := ((x.dropPrefix? "Self.").map (·.toString)).getD x

/-- Whether the text `s` of a type names the parameter `x`. -/
def mentions (x s : Name) : Bool :=
  (s.splitToList fun c => !(c.isAlphanum || c == '_')).contains x

/-- The arguments of the generic type `g` in the type `u`, if it applies `g`. -/
def writtenArguments (g : Name) (u : Ty) : List Ty :=
  match writtenTy u with
  | .fn us r _ => if appliedGeneric? r == some g then us.toList.map (·.2.2) else []
  | _ => []

mutual
/-- Compares the type `p` of a parameter of a call with the type `u` of its
argument, and gives what this tells of the open parameters. `structs` and
`source` tell what the structs are. -/
def matchTy (st : State) : Nat → Ty → Ty → Found → Found
  | 0, _, _, f => f
  | n + 1, p, u, f => match p, u with
    | .list p, .list u => matchTy st n p u f
    | .array p k, .array u k' => if k == k' then matchTy st n p u f else f
    | .struct s, u =>
      if f.names.contains (paramName s) then
        f.add (paramName s) (((typeNumber? u).map fun k => .value (st.sizeValue k) .int).getD (.type (settledTy u))) else
      match nameParts s, u with
      | some ("Array", [.brackets [(_, t), (_, k)]]), .array u k' =>
        matchArg st n k (.value (st.sizeValue k') .int) (matchArg st n t (.type u) f)
      | some ("StaticTuple", [.brackets [(_, t), (_, k)]]), u => match writtenArguments "StaticTuple" u with
        | [t', k'] => matchArg st n k (.value (st.sizeValue ((typeNumber? k').getD 0)) .int) (matchArg st n t (.type t') f)
        | _ => f
      | some ("IndexList", [.brackets [(_, k)]]), u | some ("BitSet", [.brackets [(_, k)]]), u =>
        match writtenArguments (if s.startsWith "BitSet" then "BitSet" else "IndexList") u with
        | [k'] => matchArg st n k (.value (st.sizeValue ((typeNumber? k').getD 0)) .int) f
        | _ => f
      | some ("SIMD", [.brackets [(_, t), (_, k)]]), u =>
        let x := match k with
          | .place (.var x) => paramName x
          | _ => ""
        let lane (v : VectorTy) := ((dtypeName? t).bind NumTy.ofDType?).all (· == v.lane)
        let f := u.vector?.elim f fun v => matchArg st n t (.value (st.dtypeOf v.lane) dtypeTy) f
        let f := match u.vector? with
          | some v => if f.lengths.contains x && lane v then f.add x (.value (st.sizeValue v.length) lengthTy) else f
          | none => f
        let text := Print.exprText 0 k
        if f.names.any fun x => mentions x text && (f.got.lookup x).isNone then { f with misfit := true } else f
      | some ("Scalar", [.brackets [(_, t)]]), .num v => matchArg st n t (.value (st.dtypeOf v) dtypeTy) f
      | some (h, [.brackets args]), .struct i => match st.structs.lookup i with
        | some (s, params) =>
          if s != h then f else
          let ps := ((signature? st.source s).getD {}).params
          match assignArgs s ps args with
          | .error _ => f
          | .ok given => given.foldl (init := f) fun f (q, es) =>
              match es, params.lookup q.name with
              | [e], some m => matchArg st n e m f
              | _, _ => f
        | none => f
      | _, _ => f
    | .fn ps r _, .struct i =>
      if (appliedGeneric? r).isNone then f else
      match writtenTy (.struct i) with
      | .fn us r' _ => if r == r' then matchAll st n (ps.toList.map (·.2.2)) (us.toList.map (·.2.2)) f else f
      | _ => f
    | .fn ps r _, .fn us r' _ =>
      matchTy st n r r' (matchAll st n (ps.toList.map (·.2.2)) (us.toList.map (·.2.2)) f)
    | _, _ => f

/-- Compares types in pairs (`matchTy`). -/
def matchAll (st : State) : Nat → List Ty → List Ty → Found → Found
  | 0, _, _, f => f
  | n + 1, p :: ps, u :: us, f => matchAll st n ps us (matchTy st n p u f)
  | _, _, _, f => f

/-- Compares an argument in brackets in the type of a parameter with the
value `m` that it has in the type of the argument. -/
def matchArg (st : State) : Nat → Expr → Meaning → Found → Found
  | 0, _, _, f => f
  | n + 1, e, m, f => match e, m with
    | .place (.var x), m =>
      match m, nameParts x with
      | .type u, some _ => matchTy st n (.struct x) u f
      | _, _ => f.add x m
    | .place (.field (.var "Self") x), m => f.add x m
    | .call "$type" [.list t []], .type u => matchTy st n t u f
    | .place (.index (.var "Scalar") t), .type (.num v) => matchArg st n t (.value (st.dtypeOf v) dtypeTy) f
    | .place (.index (.var "List") (.list t [])), .type u => matchTy st n t u f
    | _, _ => f
end

/-- The one argument in brackets that a place at an index is, such as `f[3]`,
and the name before it. -/
def bracketed? : Place → Option (Name × List BracketArg)
  | .var x => match nameParts x with
    | some (g, [.brackets args]) => some (g, args)
    | _ => none
  | .index (.var g) i => some (g, indexArgs i)
  | _ => none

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
  | .place p => match p with
    | .var x => match VectorTy.ofName? x with
      | some v => pure (some (.type v.ty))
      | none => known p
    | _ => known p
  | .call "$type" [.list t []] => some <$> .type <$> r.ty sc t
  | _ => pure none

/-- Whether the parameter `p`, in the scope `sc`, is a type, whose bounds are
traits, or else the type of the value that it is. -/
def paramTy (r : Reader) (sc : Scope) (p : CtParam) : M (Option Ty) := do
  if p.ty != .unknown then return some (← r.ty sc p.ty)
  match p.bounds with
  | [] => pure none
  | [k] =>
    if isFunctionTrait k then return none
    if (← sourceStruct? k).any (·.trait) || preludeTraits.contains k then return none
    match sc.names.lookup k <|> (← constantOf none "" [] k) with
    | some m => match ← force r sc m with
      | .traits _ => pure none
      | .type t => pure (some t)
      | _ => reject sc (.valueAsType k)
    | none => if isStaticType k && (← sourceStruct? k).all isLibraryDType then pure (some (.struct k)) else pure (some (← r.ty sc (preludeType? k |>.getD (.struct k))))
  | _ => pure none

/-- The traits that bound the type parameter `p`: a bound may be a constant
that names several. -/
def boundsOf (r : Reader) (sc : Scope) (p : CtParam) : M (List Name) := do
  let parts ← p.bounds.mapM fun k => do
    match sc.names.lookup k <|> (← constantOf none "" [] k) with
    | some m => match ← force r sc m with
      | .traits ks => pure ks
      | _ => pure [k]
    | none => pure [k]
  parts.flatten.mapM (readTrait r sc)

/-- Rejects the type `t` for the parameter `p` when it names what nothing
declares, or does not meet a bound of `p`. -/
def checkBounds (r : Reader) (sc : Scope) (p : CtParam) (t : Ty) : M Unit := do
  let st ← get
  if let some x := unknownIn st t then reject sc (.unknownVariable x)
  let bounds ← boundsOf r sc p
  -- A trait that only a claim gives needs the claim here.
  let given_ (k : Name) : Bool := match t with
    | .struct a => (st.conforms.find? fun (b, l, _) => a == b && k == l).all fun (_, _, claim, _) =>
      proved? sc.facts claim == some true
    | _ => true
  if let some k := bounds.find? fun k => !(meets st t k && given_ k) then
    reject sc (.typeMismatch (.struct k) t)

/-- What the argument `e`, in the scope `sc`, gives the parameter `p`, whose
bounds are read in the scope `own`. -/
def argumentFor (r : Reader) (sc own : Scope) (p : CtParam) (e : Expr) : M Meaning := do
  match ← paramTy r own p with
  | none =>
    -- `None` is a value, whose type is `NoneType`.
    if e == .place (.var "None") then reject sc (.typeMismatch (.struct "AnyType") .noneType)
    match ← r.meaning sc .unknown e with
    | .type t =>
      let t := ordinaryType t
      checkBounds r { own with facts := sc.facts } p t
      pure (.type t)
    | .traits ks => pure (.traits ks)
    | .family g => reject sc (.invalidType (.struct g))
    | _ =>
      let named := match e with
        | .place p => (bracketed? p).map (·.1)
        | _ => none
      if let some g := named then
        let p := (← get).source
        unless (sc.names.lookup g).isSome || p.structs.any (·.name == g) || p.funs.any (·.name == g) ||
            p.constants.any (·.name == g) do
          if preludeGenerics.contains g then outside s!"the type `{g}[…]`"
          unless preludeNonTraits.contains g do reject sc (.unknownVariable g)
      notType sc e
  | some t =>
    let m ← r.meaning sc t e
    match m with
    | .value .. => pure m
    | _ => reject sc (.typeMismatch t .unknown)

/-- The values of the parameters `sig` of the declaration `g`: the arguments
in brackets `args`, then what `infer` finds for those that are open, then the
default values. `lost` is the error when that fits no parameter or leaves one
without a value. The parameters may name the ones before them, and `outer`;
a claim may ask for the types of the parameters `ps` in parentheses. -/
def bindParams (r : Reader) (sc : Scope) (g : Name) (sig : CtSig) (outer : List (Name × Meaning))
    (args : List BracketArg) (infer : Found → M Found := pure) (lost : Option CheckError := none)
    (ps : List Param := []) : M (List (Name × Meaning)) := do
  if g == "_RegisterPackType" && args.length != 2 && (← get).source.imported.contains g then
    outside "a pack of registers that does not hold two"
  let given ← match assignArgs g sig.params args with
    | .ok given => pure given
    | .error e => reject sc e
  let outer := outer ++ (← envOf g).names
  let own (bound : List (Name × Meaning)) : Scope := { sc with names := bound ++ outer, static := true }
  let static : Scope := { sc with static := true }
  let mut bound : List (Name × Meaning) := []
  for (p, es) in given do
    match p.kind, es with
    | .variadic, [.call "$spread" [e]] =>
      let .place q := e | reject sc .badUnpack
      let some m ← r.known static q | reject sc .badUnpack
      let types := (← paramTy r (own bound) p).isNone
      match m with
      | .types _ ts _ => if !types then reject sc (.typeMismatch .int .unknown) else
        ts.forM (checkBounds r sc p)
        bound := bound ++ [(p.name, .types p.name ts [])]
      | .value _ t => if types || t matches .array .. then reject sc (.typeMismatch .unknown t) else
        bound := bound ++ [(p.name, m)]
      | _ => reject sc .badUnpack
    | .variadic, es =>
      if es.any (· matches .call "$spread" _) then reject sc .badUnpack
      let one ← paramTy r (own bound) p
      if one.isNone then
        -- What the brackets do not give, the arguments for `*a: *Ts` do.
        if es.isEmpty then continue
        let ts ← es.mapM fun e => do
          match ← argumentFor r static (own bound) { p with kind := .either } e with
          | .type t => pure t
          | _ => reject sc (.typeMismatch (.struct "AnyType") .unknown)
        bound := bound ++ [(p.name, .types p.name ts [])]
        continue
      let ms ← es.mapM (argumentFor r static (own bound) { p with kind := .either })
      let t := (ms.head?.bind fun | .value _ t => some t | _ => none).getD (one.getD .int)
      let es := ms.filterMap fun | .value e _ => some e | _ => none
      let es ← if t == dtypeTy then es.mapM (runningDType r) else pure es
      -- Of no type, so that a use of it makes it whatever its type.
      bound := bound ++ [(p.name, .value (.list (.array t es.length) es) .unknown)]
    | _, .call "$spread" _ :: _ => reject sc .badUnpack
    | _, e :: _ => bound := bound ++ [(p.name, ← argumentFor r static (own bound) p e)]
    | _, [] => pure ()
  let left := (sig.params.map (·.name)).filter fun x => (bound.lookup x).isNone
  let lengths := (sig.params.filter (·.bounds == ["SIMDLength"])).map (·.name)
  let found ← if left.isEmpty then pure { names := [] } else infer { names := left, lengths }
  if found.misfit then reject sc (lost.getD (.typeMismatch .unknown .unknown))
  let mut all : List (Name × Meaning) := []
  for p in sig.params do
    let m ← match bound.lookup p.name, found.got.lookup p.name, p.default with
      | some m, _, _ => pure m
      | none, some (.type t), _ =>
        match lost with
        | none => checkBounds r (own all) p t
        | some e => if ((checkBounds r (own all) p t).run (← get)) matches .error (.rejected _) then reject sc e
        pure (.type t)
      | none, some (.types x ts _), _ => do
        ts.forM (checkBounds r sc p)
        pure (.types x ts [])
      | none, some m, _ => pure m
      | none, none, some e => argumentFor r (own (all ++ bound)) (own (all ++ bound)) p e
      | none, none, none => if p.kind == .variadic then pure (.types p.name [] []) else reject sc (lost.getD (.arityMismatch g sig.params.length args.length))
    all := all ++ [(p.name, asBound p m)]
  for c in sig.claims do
    let ps ← if asksForType c then ps.mapM fun p => do pure { p with ty := ← r.ty (own all) p.ty } else pure []
    let sc' := (own all).dynamics (ps.map (·.name))
    let claim ← r.expr { sc' with within := { sc'.within with params := ps ++ sc'.within.params } } c
    let st ← get
    match proved? sc.facts (claimOf st.table (joinChains claim)) with
    | some true => pure ()
    | some false => reject sc (.violatedConstraint (.struct g) "where")
    | none => if st.checking then reject sc (.unprovenConstraint g)
  pure all

/-- The type of each parameter of `ps` that one of the arguments `args` of a
call fills, by its place or its name, with that argument, in the order of the
parameters; the others take their default values. `key` is the name of the
declaration in `Program.defaults`. -/
def filledBy (p : Program) (key : Name) (ps : List Param) (args : List Expr) :
    Except Misbinding (List (Ty × Expr)) := do
  let (names, values) := (args.map splitKeyword).unzip
  let params := spreadKeywords names (spreadFormals names (formalParams p key ps))
  let filled ← bindArgs (params.map (·.2)) names
  pure ((params.zip filled).filterMap fun ((q, _), i) => (i.bind (values[·]?)).map (q.ty, ·))

/-- The error of a call of `g`, with `n` arguments for its `k` parameters,
that `why` says do not fit. -/
def misfit (g : Name) (k n : Nat) : Misbinding → CheckError
  | .unexpected x => .unexpectedKeyword x
  | _ => .arityMismatch g k n

/-- The name of the method `m` of the library with `brackets` after it, in which
the constants of the scope `sc` have their values: `v.slice[K]()` for `K` = 2
is `v.slice[2]()`. -/
def libraryName (r : Reader) (sc : Scope) (m : Name) (brackets : List BracketArg) : M Name := do
  if brackets.isEmpty then return m
  let args ← brackets.mapM fun (x, e) => do
    let e ← if e matches .place (.field (.var "DType") _) then pure e else
      match ← r.meaning { sc with static := true } .unknown e with
      | .value e _ => pure e
      | _ => pure e
    pure (x.elim "" (· ++ "=") ++ Print.exprText 0 e)
  pure s!"{m}[{", ".intercalate args}]"

/-- What the arguments of a call, which stand in the scope `sc` beside the
types of the parameters that they fill, tell of the parameters in brackets
that these types name. -/
def inferFrom (sc : Scope) (filled : List (Ty × Expr)) (f : Found) : M Found := do
  let st ← get
  let mut f := f
  for (p, e) in filled do
    if let some t := packTyName? p then
      f := f.addToPack (paramName t) (((← typeOf sc e).map settledTy).getD .unknown)
      continue
    if f.names.all fun x => (f.got.lookup x).isSome then continue
    if let some u ← typeOf sc e then
      -- A literal `[e₁, …]` is a list where a list is expected.
      let u := match p, e, u with
        | .list _, .list .unknown _, .array u _ => .list u
        | _, _, u => u
      f := matchTy st 100 p u f
  pure f

/-- What the default values that a call with the arguments `args` of the
declaration `key` takes, whose parameters are `ps`, tell of the parameters in
brackets that the arguments leave open, unless they name one (#1689). `outer` are the names in scope
there. -/
def inferDefaults (r : Reader) (key : Name) (ps : List Param) (outer : List (Name × Meaning)) (args : List Expr)
    (f : Found) : M Found := do
  let source := (← get).source
  let some ds := source.defaults.lookup key | return f
  let names := args.map (splitKeyword · |>.1)
  let params := spreadKeywords names (spreadFormals names (formalParams source key ps))
  let .ok taken := bindArgs (params.map (·.2)) names | return f
  let mut f := f
  for ((q, _), i) in params.zip taken do
    if f.got.length == f.names.length then break
    if let (none, some e) := (i, (ds.lookup q.name).filter fun e => !f.names.any (Expr.names · e)) then
      let st ← get
      if let .ok (.value _ u, _) := (r.meaning { names := outer, within := declScope key, static := true } .unknown e).run st then
        f := matchTy st 100 q.ty (settledTy u) f
  pure f

end MojoGrimoire.Comptime
