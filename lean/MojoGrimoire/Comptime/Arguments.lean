import MojoGrimoire.Comptime.Grant
import MojoGrimoire.Comptime.MadeStructs
import MojoGrimoire.Comptime.HeldFunctions
import MojoGrimoire.Comptime.Match
import MojoGrimoire.Comptime.TypeArguments
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Check.Binding
import MojoGrimoire.Comptime.Packs

/-!
The values of parameters in brackets: given in brackets, or else inferred
from the types of the arguments of the call, or else a default value.

A value converts to the type of its parameter as an
argument of a call does, and a type must meet the bounds of its parameter
(`tests/sweep/comptime-params/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The one argument in brackets that a place at an index is, such as `f[3]`,
and the name before it. -/
def bracketed? : Place → Option (Name × List BracketArg)
  | .var x => match nameParts x with
    | some (g, [.brackets args]) => some (g, args)
    | _ => none
  | .index (.var g) i => some (g, indexArgs i)
  | _ => none

/-- The structs with parameters in brackets that the type or the bounds of the
parameter `p` name. -/
def structsOf (source : Program) (p : CtParam) : List Name :=
  let words (s : Name) := s.splitToList fun c => !(c.isAlphanum || c == '_')
  ((p.bounds ++ Ty.structNames p.ty).flatMap words).filter fun s => (signature? source s).any (!·.params.isEmpty)

/-- The structs that the parameters of the structs `todo` need, and those need in
turn, with `seen`, at most `fuel` of them. -/
def neededStructs (source : Program) : Nat → List Name → List Name → List Name
  | _, seen, [] => seen
  | 0, seen, _ => seen
  | fuel + 1, seen, s :: todo =>
    let next := (((signature? source s).getD {}).params.flatMap (structsOf source)).filter (!seen.contains ·)
    neededStructs source fuel (next ++ seen) (next ++ todo)

/-- A struct that the type of the parameter `p` names and whose own parameters
need that struct, so that nothing can say what it is. -/
def selfNeeding? (source : Program) (p : CtParam) : Option Name :=
  (structsOf source p).find? fun s => (neededStructs source (source.structs.length + 1) [] [s]).contains s

/-- Whether the parameter `p`, in the scope `sc`, is a type, whose bounds are
traits, or else the type of the value that it is. -/
def paramTy (r : Reader) (sc : Scope) (p : CtParam) : M (Option Ty) := do
  if let some s := selfNeeding? (← get).source p then reject sc (.recursiveStruct s)
  if p.ty != .unknown then return some (← r.ty sc p.ty)
  match p.bounds with
  | [] => pure none
  | [k] =>
    if isFunctionTrait k then return none
    if namesLiterals (← get).source k && (sc.names.lookup k).isNone then return some (.struct k)
    if (← sourceStruct? k).any (·.trait) || preludeTraits.contains k then return none
    match sc.names.lookup k <|> (← constantOf none "" [] k) with
    | some m => match ← force r sc m with
      | .traits _ => pure none
      | .type t => pure (some t)
      | _ => reject sc (.valueAsType k)
    | none => if isStaticType k && (← sourceStruct? k).all (fun sd => isLibraryDType sd || isLibraryLength sd) then pure (some (.struct k)) else pure (some (← r.ty sc (preludeType? k |>.getD (.struct k))))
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
declares, or does not meet a bound of `p`. That of an
argument, for which `inferred` holds, may lack more (`valueLacks`). -/
def checkBounds (r : Reader) (sc : Scope) (p : CtParam) (t : Ty) (inferred : Bool := false) : M Unit := do
  let st ← get
  if let some x := unknownIn st t then reject sc (.unknownVariable x)
  if leavesOrigin t && !(isView t) then reject sc (.typeMismatch (.struct "AnyType") t)
  let bounds ← boundsOf r sc p
  -- A trait that only a claim gives needs the claim here.
  let given_ (k : Name) : Bool := match t with
    | .struct a => (st.conforms.find? fun (b, l, _) => a == b && k == l).all fun (_, _, claim, _) =>
      proved? sc.facts claim == some true
    | _ => true
  if let some k := bounds.find? fun k => !(meets st t k && given_ k) || inferred && valueLacks t k then
    reject sc (lackedTrait k t)

/-- The type that the argument `e` in brackets is, when it names a struct with
origin parameters and their origins, `V[origin_of(a)]` (#1822). -/
def heldArgument? (r : Reader) (sc : Scope) (e : Expr) : M (Option Meaning) := do
  let .place p := e | return none
  let some (g, args) := bracketed? p | return none
  let source := (← get).source
  let own := refOrigins source g
  if own.isEmpty || (sc.names.lookup g).isSome then return none
  let read ← args.mapM fun (x, a) => do
    pure ((x, a), ← givenOrigin? (fun p => return (← r.known sc p).isSome) a)
  let named := read.filterMap fun ((x, _), o) => x.bind fun x => o.map (x, ·)
  let plain := read.filterMap fun ((x, _), o) => if x.isNone then o else none
  let places := own.map (·.1) |>.filter fun o => (named.lookup (paramName o)).isNone
  if named.length + plain.length != own.length then return none
  let kind (ps : List OriginPart) : PointerKind := match ps.findSome? (·.canChange?) with
    | some true => .changing
    | some false => .reading
    | none => .inferred
  let origins := own.map fun (o, ps) =>
    (kind ps, ((named.lookup (paramName o)) <|> ((places.zip plain).lookup o)).getD .open)
  let others := (read.filter (·.2.isNone)).map (·.1)
  let text : BracketArg → String := fun (x, a) => (x.elim "" (· ++ "=")) ++ match a with
    | .call "$type" [.list t []] => Print.tyText t
    | a => Print.exprText 0 a
  let t ← if others.isEmpty then r.meaning sc .unknown (.place (.var g)) else
    r.meaning sc .unknown (.place (.var s!"{g}[{", ".intercalate (others.map text)}]"))
  match t with
  | .type (.struct x) => pure (some (.type (.struct (withOrigins x origins))))
  | _ => pure none

/-- The type of the value `e` of compile time, when it is the name of a function of the program `out`. -/
def namedFunctionTy? (out : Program) (e : Expr) : Option Ty :=
  match e with
  | .place (.var f) => (findFun out f).map (functionTy out)
  | _ => none

/-- What the argument `e`, in the scope `sc`, gives the parameter `p`, whose
bounds are read in the scope `own`. -/
def argumentFor (r : Reader) (sc own : Scope) (p : CtParam) (e : Expr) : M Meaning := do
  -- A conditional in brackets has no type to expect of `.c`, but that of its other arm.
  if let .call "$if" [_, a, b] := e then
    if startsExpected a && startsExpected b then reject sc .caseWithoutType
  match ← paramTy r own p with
  | none =>
    -- `None` is a value, whose type is `NoneType`.
    if e == .place (.var "None") then reject sc (.typeMismatch (.struct "AnyType") .noneType)
    match ← (← heldArgument? r sc e).elim (r.meaning sc .unknown e) pure with
    | .type t =>
      let t := ordinaryType t
      -- `type_of(Int)` is a type that no value has, and none for a parameter either.
      if (← get).instances.any fun (k, x) => t == .struct x && (k.startsWith "AnyStruct[" || k.startsWith "AnyTrait[") then
        reject sc (.typeMismatch (.struct "AnyType") t)
      checkBounds r { own with facts := sc.facts } p t
      pure (.type t)
    | .traits ks => pure (.traits ks)
    | .family g .. => reject sc (.typeMismatch (.struct "AnyType") (.struct g))
    | _ =>
      let out := (← get).out
      let named := match e with
        | .place p => (bracketed? p).map (·.1) <|> match p with
          | .var x => if (nameParts x).isNone && (nameError out true x) matches some (.unknownVariable _) then some x else none
          | _ => none
        | _ => none
      if let some g := named then
        let p := (← get).source
        unless (sc.names.lookup g).isSome || p.structs.any (·.name == g) || p.funs.any (·.name == g) ||
            p.constants.any (·.name == g) do
          if literalTypes.contains g then reject sc (.typeMismatch .unknown .unknown)
          if preludeGenerics.contains g then outside s!"the type `{g}[…]`"
          unless preludeNonTraits.contains g do reject sc (.unknownVariable g)
      notType sc e
  | some t =>
    if let some l := literalsIn? (← get).source t then
      -- The value of a type of literals is a literal wherever it stands.
      let .value v _ ← r.meaning sc .unknown e | reject sc (.typeMismatch t .unknown)
      let some v := literalAs? l v | reject sc (.typeMismatch t .unknown)
      return .value v .unknown
    let m ← r.meaning sc t e
    match m with
    | .value .. => pure m
    | _ => reject sc (.typeMismatch t .unknown)

/-- What a declaration with parameters has of them already, where brackets
have given some (`Meaning.family`): their values, with those of the names
around the declaration, and the ones that have their default values. -/
abbrev Start := List (Name × Meaning) × List Name

/-- The parameters of `sig` that `start` leaves open. -/
def openFrom (sig : CtSig) (start : Start) : List CtParam :=
  sig.params.filter fun p => (start.1.lookup p.name).isNone && !start.2.contains p.name

/-- The names around the declaration of `sig` that `start` has. -/
def namesAround (sig : CtSig) (start : Start) : List (Name × Meaning) :=
  start.1.filter fun (x, _) => !sig.params.any (·.name == x)

/-- What the arguments in brackets `args` give the parameters of `sig` that
`start` leaves open, after what it gives. The parameters may name the ones
before them, and `outer`. What the type of a value tells of those before `//`
comes first. -/
def givenValues (r : Reader) (sc : Scope) (g : Name) (sig : CtSig) (outer : List (Name × Meaning))
    (args : List BracketArg) (start : Start) : M (List (Name × Meaning)) := do
  if g == "_RegisterPackType" && args.length != 2 && (← get).source.imported.contains g then
    outside "a pack of registers that does not hold two"
  let given ← match assignArgs g (openFrom sig start) args with
    | .ok given => pure given
    | .error e => reject sc e
  let outer := outer ++ (← envOf g).names
  let own (bound : List (Name × Meaning)) : Scope := { sc with names := bound ++ outer, static := true }
  let static : Scope := { sc with static := true }
  let mut bound := start.1.filter fun (x, _) => sig.params.any (·.name == x)
  let unnamed := (openFrom sig start).filter fun p => p.kind == .inferred && !args.any (·.1 == some p.name)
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
    | _, e :: _ =>
      let names := (unnamed.map (·.name)).filter fun x => (bound.lookup x).isNone
      let text := p.bounds.headD (Print.tyText p.ty)
      if names.any (mentions · text) then
        if let .value v u ← r.meaning static .unknown e then
          let u := (namedFunctionTy? (← get).out v).getD u
          let lengths := (unnamed.filter (·.bounds == ["SIMDLength"])).map (·.name)
          let t := if p.ty == .unknown then .struct text else p.ty
          bound := bound ++ (← matchTy r (own bound) 100 t (settledTy u) { names, lengths }).got
      bound := bound ++ [(p.name, ← argumentFor r static (own bound) p e)]
    | _, [] => pure ()
  pure bound

/-- What the function types that bound type parameters of `sig` tell of the open
parameters (#1918): with `[Q: AnyType, F: def() raises Q]` the function type of what
`F` is, by `known` or by what is found already, tells `Q`. `own` is the scope of
the parameters. -/
def throughBounds (r : Reader) (own : Scope) (sig : CtSig) (known : List (Name × Meaning)) (f : Found) : M Found :=
  sig.params.foldlM (init := f) fun f p => do
    let some want := calledAs? p | return f
    let some (.type t) := (known.lookup p.name) <|> (f.got.lookup p.name) | return f
    (callTypes (← get) t).foldlM (init := f) fun f have_ => matchTy r own 100 want have_ f

/-- The values of the parameters `sig` of the declaration `g`: those that it has
from `start` on, the arguments in brackets `args`, then what `infer` finds for
those that are open, then the default values. `lost` is the error when that
fits no parameter or leaves one without a value; without it, an argument does
not fit when its type there still names that one. The parameters may name the
ones before them, and `outer`; the claims may name the arguments `ps` too. -/
def bindParams (r : Reader) (sc : Scope) (g : Name) (sig : CtSig) (outer : List (Name × Meaning))
    (args : List BracketArg) (infer : Found → M Found := pure) (lost : Option CheckError := none)
    (start : Start := ([], [])) (ps : List Param := []) : M (List (Name × Meaning)) := do
  let outer := namesAround sig start ++ outer
  let own (bound : List (Name × Meaning)) : Scope := { sc with names := bound ++ outer, static := true }
  let bound ← givenValues r sc g sig outer args start
  let left := (sig.params.map (·.name)).filter fun x => (bound.lookup x).isNone && !start.2.contains x
  let lengths := (sig.params.filter (·.bounds == ["SIMDLength"])).map (·.name)
  let found ← if left.isEmpty then pure { names := [] } else infer { names := left, lengths }
  let found ← if found.got.length == found.names.length then pure found else throughBounds r (own bound) sig bound found
  if found.misfit then reject sc (lost.getD (.typeMismatch .unknown .unknown))
  let mut all : List (Name × Meaning) := []
  for p in sig.params do
    let m ← match bound.lookup p.name, found.got.lookup p.name, p.default with
      | some m, _, _ => do
        -- A function type that is written is no function's own, and has no function trait.
        if (calledAs? p).isSome && args.any fun (x, e) => x.all (· == p.name) && writtenType? e matches some (.fn ..) then
          if m matches .type (.fn ..) then reject sc (.typeMismatch (.struct p.name) .unknown)
        pure m
      | none, some (.type t), _ =>
        -- Only a function type as a bound takes a function with a `ref` parameter (#934).
        if takesReference t && (calledAs? p).isNone then reject sc (.arityMismatch g 1 0)
        match lost with
        | none => checkBounds r (own all) p t true
        | some e => if ((checkBounds r (own all) p t true).run (← get)) matches .error (.rejected _) then reject sc e
        if let some ks := found.hidden.lookup p.name then
          let source := (← get).source
          if (boundNames source (source.structs.length + 1) p.bounds).any ks.contains ||
              (ks.contains heldFunction && (← get).checking && (calledAs? p).isSome) then
            reject sc (lost.getD (.typeMismatch (.struct p.name) t))
        if let some e := boundConversionError? p t (found.held.contains p.name) then reject sc (lost.getD e)
        pure (.type t)
      | none, some (.types x ts _), _ => do
        ts.forM (checkBounds r sc p · true)
        pure (.types x ts [])
      | none, some m, _ => pure m
      | none, none, some e => argumentFor r (own (all ++ bound)) (own (all ++ bound)) p e
      | none, none, none =>
        if p.kind == .variadic then pure (.types p.name [] []) else
        reject sc (lost.getD (match found.filled.find? (mentions p.name <| Print.tyText ·) with
          | some t => .typeMismatch t .unknown
          | none => .arityMismatch g sig.params.length args.length))
    let want ← if m matches .type (.fn ..) then (calledAs? p).mapM (r.ty (own all)) else pure none
    let held := ((found.hidden.lookup p.name).getD []).contains heldFunction
    all := all ++ [(p.name, want.elim m (asBound · m held))]
  for c in sig.claims do
    let ps ← if asksForType c || ps.any (Expr.names ·.name c) then ps.mapM fun p => do pure { p with ty := ← r.ty (own all) p.ty } else pure []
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

/-- The error of a call of the function `g`, which has no parameters in
brackets, with `brackets`, by the first of these, where `several` says whether the
program has more than one of the name. -/
def noBrackets (g : Name) (several : Bool) (brackets : List BracketArg) : CheckError :=
  if several then .noMatchingInit (.struct g) else match brackets.head?.bind (·.1) with
  | some x => .unexpectedKeyword x
  | none => .arityMismatch g 0 brackets.length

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

end MojoGrimoire.Comptime
