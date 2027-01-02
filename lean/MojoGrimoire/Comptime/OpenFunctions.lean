import MojoGrimoire.Comptime.Claims
import MojoGrimoire.Comptime.Conditions
import MojoGrimoire.Comptime.EvaluatedCalls
import MojoGrimoire.Comptime.Match
import MojoGrimoire.Comptime.Promises
import MojoGrimoire.Comptime.TypeArguments

/-!
What fits a function type with parameters in brackets (#2504): a function whose brackets hold as many
parameters, of the same kinds, types and bounds in the same order, and which fits the rest as it would
without them. The names are free, so both are compared with one unknown value for each pair of
parameters (`tests/sweep/lambda-forms-types/README.md`, points 3 of the rules C and D).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A function with parameters in brackets, as what fits a function type: its signature in brackets,
its function type, and the names around it. -/
structure OpenSignature where
  sig : CtSig
  type : Ty
  names : List (Name × Meaning) := []

/-- The function type of `fd`, whose parameters have no names there but for their kinds. A result `type_of(x)` of a
parameter `x` is the type of that one. -/
def openWritten (fd : FunDecl) (m : Markers) : Ty :=
  let name (p : Param) (i : Nat) : Option Name :=
    if (packOf? p.name).isSome then
      ({ name := "", kind := if p.name.startsWith keywordsMark then .keywords else .variadic } : Formal).encode
    else if m.keywordOnly i then ({ name := p.name, kind := .keyword } : Formal).encode else none
  let ps := (fd.params.filter (·.conv != .out)).zipIdx.map fun (p, i) => (name p i, p.conv, p.ty)
  let result := ((fd.params.find? fun p => fd.result == .struct s!"{typeOfWord}({p.name})").map (·.ty)).getD fd.result
  fd.raises.fnTy (.ofList ps) (fd.origin.elim result (referenceResult · result))

/-- Whether a function with the signature `have_` fits the type `want`, a `thin` one if `thin`
holds: a bound forgets the claims of the function. -/
def fitsOpen (r : Reader) (want have_ : OpenSignature) (thin : Bool) : M Bool := do
  let st ← get
  let source := st.source
  let implied (ks : List Name) : List Name :=
    let ks := ks.flatMap (traitAndParents source)
    (if ks.contains "Copyable" then "Movable" :: ks else ks).eraseDups
  let test : M Bool := do
    let ps := writtenFirst want.sig.params
    let qs := writtenFirst have_.sig.params
    if ps.length != qs.length then return false
    let mut a := want.names
    let mut b := have_.names
    let scope (names : List (Name × Meaning)) : Scope := { names, within := declScope "", static := true }
    for ((p, q), i) in (ps.zip qs).zipIdx do
      let many := p.kind == .variadic
      if many != (q.kind == .variadic) then return false
      match ← paramTy r (scope a) p, ← paramTy r (scope b) q with
      | none, none =>
        -- A bound of the function that a constant names is the same as no other, not even as itself.
        for k in q.bounds do if (← constantOf none "" [] k).isSome then return false
        let (ks, ls) := (← boundsOf r (scope a) p, ← boundsOf r (scope b) q)
        unless (implied ks).all (implied ls).contains && (implied ls).all (implied ks).contains do return false
        let t := Ty.struct (← declareBounded "open" s!"T{i}" ks).name
        let known (x : Name) : Meaning := if many then .types x [t] ["0"] else .type t
        a := (p.name, known p.name) :: a
        b := (q.name, known q.name) :: b
      | some t, some u =>
        if let (.struct k, .struct l) := (t, u) then
          if let (some w, some h) := (st.openTypes.lookup k, st.openTypes.lookup l) then
            -- The names of a function type inside another one count.
            if k != l && (w.2.2.1 != h.2.2.1 || w.1 != h.1) then return false
            let m := Meaning.type (.struct k)
            a := (p.name, m) :: a
            b := (q.name, m) :: b
            continue
        if t != u then return false
        let own := if many then Ty.list t else if t == lengthTy then .int else t
        let e ← if t == dtypeTy then pure (dtypeValue s!"$open{i}") else symbolFor (unknownNorm own s!"open {i}") own
        let m := Meaning.value e (if many then .unknown else if t == lengthTy || t == dtypeTy then t else settledTy t)
        a := (p.name, m) :: a
        b := (q.name, m) :: b
      | _, _ => return false
    -- Names, default values and markers are free: only `*xs` and `**k` have to be the same.
    let free (t : Ty) : Ty := match t with
      | .fn qs res effect =>
        let ps := FnParams.ofList (qs.toList.map fun (x, c, u) =>
          let f := typeFormal x
          (if f.takesMany then ({ name := "", kind := f.kind } : Formal).encode else none, c, u))
        .fn (qs.raised.elim ps (ps.raising ·)) res effect
      | t => t
    let claim (names : List (Name × Meaning)) (c : Expr) : M Claim := do conditionClaim (← r.expr (scope names) c)
    let wanted ← withFacts r (scope a) (← want.sig.claims.mapM (claim a))
    let own ← withFacts r (scope b) (← have_.sig.claims.mapM (claim b))
    let t ← r.ty wanted (free want.type)
    let u ← r.ty own (free have_.type)
    unless fits t u do return false
    if !thin then return true
    have_.sig.claims.allM fun c => do pure (proved? wanted.facts (← claim b c) == some true)
  match test.run { st with checking := true } with
  | .ok (fit, _) => pure fit
  | .error _ => pure false

/-- The function type with the name `k` in the program as what a function may fit. -/
def openSignature? (k : Name) : M (Option (OpenSignature × Bool)) := do
  pure (((← get).openTypes.lookup k).map fun (sig, thin, type, names) => ({ sig, type, names }, thin))

/-- The function that the open declaration `m` is, as what may fit a function type, with its name in
`Program.defaults`. Several functions of one name fit none: for a `bound` that is
a call that nothing tells apart, unless their brackets do. -/
def openFunctionOf? (sc : Scope) (m : Meaning) (bound : Bool) : M (Option (OpenSignature × Name × FunDecl)) := do
  let .family g given closed := m | return none
  let source := (← get).source
  let all := source.funs.filter (·.name == g)
  let some fd := all.head? | return none
  if all.length > 1 then
    let sigs := (List.range all.length).map fun k => ((signature? source (signatureKey none g k)).getD {}).params.map (·.kind)
    reject sc (if bound && sigs.eraseDups.length == 1 then .ambiguousCall g else .typeMismatch .unknown .unknown)
  let sig := (signature? source (signatureKey none g 0)).getD {}
  -- One that brackets leave to its default value has it.
  let left := sig.params.filter fun p => (given.lookup p.name).isNone && !closed.contains p.name
  let names := given ++ (← envOf g).names
  pure (some ({ sig := { sig with params := left }, type := openWritten fd ((source.markers.lookup g).getD {}), names }, g, fd))

/-- The function that the method `m` of the type `t` is, when it has parameters in brackets, with the
receiver as its first argument. The program then has it. -/
def openMethod? (sc : Scope) (t : Ty) (m : Name) : M (Option Meaning) := do
  let .struct x := t | return none
  let st ← get
  let some (s, given) := st.structs.lookup (heldStruct x) | return none
  let some sd ← instanceDecl? x s | return none
  let ms := sd.methods.filter (·.name == m)
  let some sig := (List.range ms.length).findSome? fun k => signature? st.source (signatureKey (some s) m k) | return none
  let [fd] := ms | do
    let sigs := (List.range ms.length).map fun k => ((signature? st.source (signatureKey (some s) m k)).getD {}).params.map (·.kind)
    reject sc (if sigs.eraseDups.length == 1 then .ambiguousCall m else .typeMismatch .unknown .unknown)
  let g := s!"{x}__{m}__method"
  unless st.source.funs.any (·.name == g) do
    let key := s ++ "." ++ m
    let copied {α : Type} (table : List (Name × α)) : List (Name × α) := ((table.lookup key).map (g, ·)).toList
    modify fun st => { st with
      envs := (g, { names := given ++ ((st.envs.lookup s).getD {}).names ++ [("Self", .type (.struct x))] }) :: st.envs
      source := Program.indexed { st.source with
        -- The checks have read the body of the method where it stands.
        funs := st.source.funs ++ [{ withSelf s fd with name := g, body := if st.checking then stubBody else fd.body }]
        signatures := (g, sig) :: st.source.signatures
        defaults := st.source.defaults ++ copied st.source.defaults
        markers := st.source.markers ++ copied st.source.markers } }
  pure (some (.family g [] []))

/-- The name under which a function with parameters keeps the function type that the constant or the
parameter in brackets was declared with, which says how a call of it is written. -/
def typedAs : Name := "$typed as"

/-- The function type with parameters `type` that such a function has, and what brackets after it have
given the parameters of the type, as `Meaning.family` has it. -/
structure HeldAs where
  type : Name
  given : List (Name × Meaning) := []
  closed : List Name := []

/-- The function `m` without the type that it was declared with, and that type (`typedAs`). -/
def heldType? (m : Meaning) : Meaning × Option HeldAs :=
  match m with
  | .family g given closed => (.family g (given.filter (·.1 != typedAs)) closed, match given.lookup typedAs with
    | some (.family type given closed) => some { type, given, closed }
    | _ => none)
  | m => (m, none)

/-- The function `m` declared with the type `h`: wherever it goes, under a new name or in a struct, its type goes too. -/
def heldAs (h : HeldAs) (m : Meaning) : Meaning :=
  match (heldType? m).1 with
  | .family g given closed => .family g ((typedAs, .family h.type h.given h.closed) :: given) closed
  | m => m

/-- The parameters that the function `m`, declared with the type `h`, leaves open, each after the one of the
type in its place. -/
def heldPairs (st : State) (m : Meaning) (h : HeldAs) : List (CtParam × CtParam) :=
  match m, st.openTypes.lookup h.type with
  | .family g given closed, some (sig, _) =>
    let own := ((signature? st.source (signatureKey none g 0)).getD {}).params
    sig.params.zip (writtenFirst (own.filter fun p => (given.lookup p.name).isNone && !closed.contains p.name))
  | _, _ => []

/-- The function `m`, declared with the type `h`, with what the parameters of the type have. -/
def settledHeld (st : State) (m : Meaning) (h : HeldAs) : Meaning :=
  let told := (heldPairs st m h).filterMap fun (p, q) => (h.given.lookup p.name).map (q.name, ·)
  match m with
  | .family g given closed => .family g (told ++ given) closed
  | m => m

/-- The function with parameters in brackets that the expression `e` names, if it names one. -/
def openNamed? (r : Reader) (sc : Scope) (e : Expr) : M (Option Meaning) := do
  let .place p := e | return none
  let isFunction (g : Name) : M Bool := return (← get).source.funs.any (·.name == g)
  match ← r.known { sc with static := true } p with
  | some m@(.family g ..) => pure (if ← isFunction g then some m else none)
  | some (.value (.place (.var x)) _) =>
    let g := if isAmbiguousName x then markedBaseName x else x
    pure (if ← isFunction g then some (.family g [] []) else none)
  | none => match p with
    | .field q m => match ← r.known { sc with static := true } q with
      | some (.type t) => openMethod? sc t m
      | _ => pure none
    | _ => pure none
  | _ => pure none

/-- The value `e` of a parameter in brackets whose type is `k`, a `thin` function type with parameters. -/
def thinValue (r : Reader) (sc : Scope) (k : Name) (e : Expr) : M Meaning := do
  let refused {α : Type} : M α := reject sc (.typeMismatch (.struct k) .unknown)
  let some (want, _) ← openSignature? k | refused
  let settled (m : Meaning) : M Meaning := do
    let (m, held) := heldType? m
    pure (held.elim m (settledHeld (← get) m))
  let m ← match ← openNamed? r sc e with
    | some m => settled m
    | none => match ← r.meaning sc .unknown e with
      | m@(.family ..) => settled m
      | .value (.funRef g) _ | .value (.place (.var g)) _ =>
        if want.sig.params.isEmpty && (← get).source.funs.any (·.name == g) then pure (.family g [] []) else refused
      | _ => refused
  let some (have_, _) ← openFunctionOf? sc m false | refused
  if ← fitsOpen r want have_ true then pure (heldAs { type := k } m) else refused

/-- The values `all` of the parameters in brackets of `sig`, in the scope `sc` of these, where each function has the
type with parameters that its own parameter says (`heldAs`), with the types of this kind that say how
the values of the others are called (`calledEntries`). -/
def withOwnTypes (r : Reader) (sc : Scope) (sig : CtSig) (all : List (Name × Meaning)) : M (List (Name × Meaning)) := do
  let st ← get
  if st.openTypes.isEmpty then return all
  let isOpen (k : Name) : Bool := (st.openTypes.lookup k).isSome
  let all : List (Name × Meaning) ← all.mapM fun (x, m) => do
    let (.family .., some p) := (m, sig.params.find? (·.name == x)) | return (x, m)
    let some (.struct k) ← paramTy r sc p | return (x, m)
    let (plain, held) := heldType? m
    if !isOpen k || held.any (·.type == k) then return (x, m)
    pure (x, heldAs { type := k } (held.elim plain (settledHeld st plain)))
  let called ← sig.params.mapM fun p => do
    match all.lookup p.name with
    | some (.type (.struct s)) =>
      return ((← boundsOf r sc p).find? isOpen).elim [] fun k => calledEntries p.name s (.struct k)
    | _ => return []
  pure (all ++ called.flatten)

/-- The method `__call__` of the struct `s` of the program, when it has parameters in brackets, as
what may fit a function type, with its name in `Program.defaults`. -/
def openCall? (s : Name) : M (Option (OpenSignature × Name × List Param)) := do
  let st ← get
  let (src, given) := (st.structs.lookup (heldStruct s)).getD (s, [])
  let key := src ++ ".__call__"
  let some sig := signature? st.source key | return none
  let some fd := (st.source.structs.find? (·.name == src)).bind (·.methods.find? (·.name == "__call__")) | return none
  let hidden := ((st.closures.lookup src).map (·.length)).getD 0
  let ps := (fd.params.drop 1).take (fd.params.length - 1 - hidden)
  let m := (st.source.markers.lookup key).getD {}
  let m := { m with star := (m.star.filter (· < 1 + ps.length)).map (· - 1), slash := m.slash.map (· - 1) }
  let names := given ++ ((st.envs.lookup src).getD {}).names ++ [("Self", .type (.struct s))]
  pure (some ({ sig, type := openWritten { fd with params := ps } m, names }, key, ps))

/-- Whether the type `t` meets the function type with parameters `k`, which is a trait: a closure, a
type parameter that such a type bounds, or a struct that declares one. -/
def meetsOpen (r : Reader) (t : Ty) (k : Name) : M Bool := do
  let .struct s := t | return false
  let some (want, _) ← openSignature? k | return false
  let some (have_, _) ← openCall? s | return false
  let st ← get
  let src := ((st.structs.lookup (heldStruct s)).map (·.1)).getD s
  let declared := (findStruct st.out s).any fun sd => sd.conformances.any fun c => isOpenFunction c || (st.openTypes.lookup c).isSome
  if (st.closures.lookup src).isNone && !declared then return false
  fitsOpen r want have_ false

/-- What the function types that bound type parameters of `sig` tell of the open
parameters (#1918): with `[Q: AnyType, F: def() raises Q]` the function type of what
`F` is, by `known` or by what is found already, tells `Q`. `own` is the scope of
the parameters. -/
def throughBounds (r : Reader) (own : Scope) (sig : CtSig) (known : List (Name × Meaning)) (f : Found) : M Found :=
  sig.params.foldlM (init := f) fun f p => do
    let some (.type t) := (known.lookup p.name) <|> (f.got.lookup p.name) | return f
    let some want := calledAs? p | do
      -- With brackets, what names a parameter of the function tells nothing.
      let (some (_, _, .fn ps res _), .struct s) := (p.bounds.findSome? openFunction?, t) | return f
      let some (have_, _) ← openCall? s | return f
      let .fn qs res' _ := have_.type | return f
      let around : Scope := { names := have_.names, within := declScope s, static := true }
      ((res :: ps.types).zip (res' :: qs.types)).foldlM (init := f) fun f (want, given) => do
        if have_.sig.params.any fun q => Print.tyText given |> mentions q.name then return f
        matchTy r own 100 want (← r.ty around given) f
    (callTypes (← get) t).foldlM (init := f) fun f have_ => matchTy r own 100 want have_ f

end MojoGrimoire.Comptime
