import MojoGrimoire.Core.WrittenValue
import MojoGrimoire.Comptime.AddedInits
import MojoGrimoire.Comptime.FunctionTraits
import MojoGrimoire.Comptime.LambdaTypes
import MojoGrimoire.Comptime.Levels
import MojoGrimoire.Comptime.Match
import MojoGrimoire.Comptime.LiteralParams
import MojoGrimoire.Comptime.MadeFunctions
import MojoGrimoire.Comptime.OpenedHeads
import MojoGrimoire.Comptime.Captures

/-!
The default values of parameters, which are computed as constants are (#1689,
`tests/sweep/defaults/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The declarations that the default values `ds` name, and those that the
default values of these name in turn, in the program `p`. -/
def namedByDefaults (p : Program) : Nat → List Name → List (Name × Expr) → List Name
  | 0, seen, _ => seen
  | n + 1, seen, ds =>
    let new := ((ds.flatMap fun (_, e) => Expr.callNames e).filter (!seen.contains ·)).eraseDups
    if new.isEmpty then seen else
      namedByDefaults p n (new ++ seen) ((p.defaults.filter fun (key, _) => new.contains (baseName key)).flatMap (·.2))

/-- Rejects each `lambda` of the default value `e` that captures something: it may use neither an
argument of the function, nor a variable around this, nor have a list. -/
def refuseCaptures (sc : Scope) : Expr → M Unit
  | .call "$if" [_, a, b] => do refuseCaptures sc a; refuseCaptures sc b
  | e => do
    let some (h, body) := e.lambda? | return
    if isUntyped h then reject sc (.invalidType .unknown)
    if h.captures.any (!·.isEmpty) then reject sc (.typeMismatch .unknown .unknown)
    for x in exprUses h.ownNames body do
      match sc.names.lookup x with
      | some .dynamic => reject sc (.valueAsType x)
      | some (.held _) | some .uncaptured => reject sc (.notCaptured x)
      | _ => pure ()

/-- The default value `e` of the parameter `p`, in the scope `sc` of its
declaration: the value of a constant of the type of `p`. An error of it is the
declaration's where the pass that checks every declaration comes to it (`own`),
and otherwise one of each call that uses the value. -/
def defaultValue (r : Reader) (sc : Scope) (p : Param) (e : Expr) (own : Bool := false) : M Expr := do
  -- A caller of a trait's method does not know the parameters in brackets of that: the value has a type of its own.
  let source := (← get).source
  let left (x : Name) : Bool := (sc.names.lookup x).isNone && (signatureOf source sc.within.name).any (·.params.any (·.name == x))
  let p := match p.ty with
    | .struct x => if !own && left (paramName x) then { p with ty := .unknown } else p
    | _ => p
  if (literalGiven? p.ty e).isSome then return e
  if literalDefault p.ty e then return e
  let read (t : Ty) : M Expr := do
    -- A view of any text shows one that the program holds from its start.
    let t := if isTextSpan t then staticText else t
    let before ← get
    let mut m ← r.meaning sc t e
    -- Only a call that takes a value of another type checks that it converts.
    if !own && t != .unknown && (← get).extra.length > before.extra.length && !takesExpected e && (untypedList e).isNone then
      if let .ok (byItself@(.value _ u), st) := (r.meaning sc .unknown e).run before then
        if u != t && u != .unknown && u != noneTy && !(u matches .fn ..) then
          set { st with extra := before.extra }
          m := byItself
    match m with
    -- A `DType` or a number of lanes is made for the running program, as each use of one is.
    | .value e' u => if u == dtypeTy then r.expr sc e else if u == lengthTy then pure (.call "SIMDLength" [e']) else settledConstant e' u
    | .type _ | .traits _ => reject sc (.typeMismatch p.ty .unknown)
    | _ => reject sc (.arityMismatch p.name 0 0)
  let words := (Print.tyText p.ty).splitToList fun c => !(c.isAlphanum || c == '_')
  let isOpen := words.any fun x => x.startsWith "_" && (sc.names.lookup x).isSome
  let opens ← match e.lambda? with
    | some (h, _) => pure ((← openedHead sc h).sig != {})
    | none =>
      -- A constant may be such a `lambda`, where the type of `p` takes one.
      let typed := (signatureOf source sc.within.name).any fun sig => (openText? sig p.ty).isSome
      if let (true, .place q) := (typed, e) then pure ((← r.known sc q) matches some (.family ..)) else pure false
  if !own then
    if opens then if let .struct c := ← r.ty sc p.ty then
      if (← get).openValues.any (·.2 == c) then return .call c []
    let given : M Expr := do
      let t ← r.ty sc p.ty
      -- An argument may give a type parameter a type that the value has not.
      let out := (← get).out
      let typeGiven : Bool := match p.ty with
        | .struct x => match sc.names.lookup (paramName x) with
          | some (.type _) => true
          | _ => false
        | _ => false
      if typeGiven then
        if let .ok (.value v u, st) := (r.meaning sc .unknown e).run (← get) then
          -- The name of a function has no type of its own, but a constant that is one has.
          let named? := match v with
            | .place (.var f) => if e == v then none else (findFun st.out f).map (functionTy st.out)
            | _ => none
          let u := if u == .unknown then named?.getD u else u
          let made := match t with
            | .struct x => (findStruct out x).any (!·.implicitInits.isEmpty)
            | .fn _ g _ => (appliedGeneric? g).isSome
            | _ => false
          unless t == u || made || converts u t || fits t u || t matches .num _ | .string do reject sc (.typeMismatch t u)
      if !isOpen then return ← read t
      -- The value gives what the type leaves open, but not where an argument does.
      match ← r.meaning sc .unknown e with
      | .value e u => if t == u || fits t u then pure e else reject sc (.typeMismatch t u)
      | _ => reject sc (.typeMismatch t .unknown)
    match given.run (← get) with
    | .ok (e, st) => set st; return e
    | .error (.rejected why) => return .call (← marked why.error) []
    | .error e => throw e
  let { out, extra := checks, .. } ← get
  let table := (← get).table
  -- Whether `e` is a value of a type that a parameter in brackets gives is known where that has a value.
  -- The origin of a view is such a parameter.
  let isUnknown : Meaning → Bool
    | .value (.call f []) _ => (table f).isSome
    | .value _ t => t == dtypeTy
    | .type (.struct a) => isArchetype out a
    | _ => false
  let unknownPart (x : Name) : Bool := (sc.names.lookup x).any isUnknown
  let ofSelf := (selfParameters (← get) sc.names).filter fun (x, _) => mentions ((x.dropPrefix "Self.").toString) (Print.tyText p.ty)
  let unknown := !takesExpected e && (untypedList e).isNone && (words.any unknownPart || ofSelf.any (isUnknown ·.2))
  modify fun st => { st with extra := [] }
  let e ← caught (do
    let t ← r.ty sc p.ty
    refuseCaptures sc e
    if opens then
      let _ ← r.meaning sc .unknown e
      return ← symbolFor (.other s!"{sc.within.name} {p.name}") t
    -- An unknown type has no initializer for a literal, and is not the type of a function that the value names
    -- without a constant: a constant that is one has a type of its own.
    if let .struct a := t then if isArchetype out a then
      if (untypedList e).isSome || inBraces e then reject sc (.noMatchingInit t)
      let ownType := match e with
        | .place (.field (.var s) x) => (constantAt? source s!"{s}.{x}").isSome
        | .place q => (constantAt? source (placeRoot q)).isSome
        | e => e.lambda?.isSome
      if let (false, .ok (.place (.var g), st)) := (ownType, (r.expr sc e).run (← get)) then
        if (findFun st.out g).isSome then reject sc (.typeMismatch t .unknown)
    if !isOpen && !isTextSpan t && !unknown && !(Ty.structNames t).any (isArchetype out) then return ← read t
    let ofType := e matches .call _ (.str _ :: _) && (Expr.callNames e).contains expectedMember
    let _ ← read (if (t matches .struct _ || isTextSpan t || unknown) && !ofType then .unknown else t)
    symbolFor (.other s!"{sc.within.name} {p.name}") (if isTextSpan t then staticText else t)) fun e => do
      let x ← marked e
      addExtra (.expr (.call x []))
      pure (.call x [])
  -- The value is not destroyed there, so its type need not allow it.
  modify fun st => { st with extra := if st.extra.isEmpty then checks else
    checks ++ [.ifElse (.call "Bool" [.bool false]) (st.extra ++ stubBody) []] }
  return e

/-- The origin `os` of a declaration with the parameters `params`, where
`names` surround it: a constant or a parameter in brackets that it names is
marked as one (`constMark`), since the checked program declares neither, and one in
a value there is known (`knownInOrigin`). -/
def markedOrigin (st : State) (names : List (Name × Meaning)) (params : List Param) (os : List OriginPart) :
    List OriginPart :=
  let value (x : Name) : Bool := (names.lookup x).isSome || st.source.constants.any fun c => c.owner.isNone && c.name == x
  os.map fun o =>
    if value o.root && !params.any (·.name == o.root) then { o with root := constMark ++ o.root }
    else { o with root := knownInOrigin value o.root }

/-- The key of the declaration `site` of the source, if it is one that has a signature. -/
def State.siteKey (st : State) : Site → Option Name
  | .func i => (st.source.funs[i]?).map fun fd => overloadName fd.name ((st.source.funs.take i).countP (·.name == fd.name))
  | .method s j => do
    let sd ← st.source.structs.find? (·.name == s)
    let fd ← sd.methods[j]?
    pure (s ++ "." ++ overloadName fd.name ((sd.methods.take j).countP (·.name == fd.name)))
  | .init s k => (st.source.structs.find? (·.name == s)).map fun sd =>
    let earlier := if k == 0 then sd.replacedInits else sd.replacedInits.take (k - 1)
    overloadName (s ++ ".__init__") (earlier.countP (·.name == "__init__"))
  | .fields _ => none

/-- The signature of the function `fd` in the scope of the names `names`, with
a stub for its body. A type may ask for the type of a parameter before it
(`typeOfMeaning`). It is the declaration `site` of the program, in whose
signature the claims `facts` are known to hold. -/
def stub (r : Reader) (names : List (Name × Meaning)) (fd : FunDecl) (site : Site := .fields "")
    (facts : List Claim := []) : M FunDecl := do
  ((← get).siteKey site).elim id (seeing ·) do
  let after (params : List Param) : Scope :=
    { names := params.reverse.map (fun p => (p.name, .dynamic)) ++ names, within := { fd with params, body := [] }, static := true, facts }
  let params ← (← withSlots r (after []) fd.params).foldlM (init := []) fun (ps : List Param) p => do
    if standsForPack p.name && !isPack p.name then return ps ++ [p]
    pure (ps ++ [{ p with ty := ← noting site p.name do takenType p.ty (← r.ty (after ps) p.ty) }])
  let result ← noting site "" do storedType (← r.ty (after params) fd.result)
  let raises ← match fd.raises with
    | .error t => do pure (.error (← noting site "" (r.ty (after params) t)))
    | raises => pure raises
  pure { fd with params, result, raises, body := stubBody, origin := fd.origin.map (markedOrigin (← get) names params) }

/-- The signature of the function `fd`, called `key` (`stub`), with a parameter
for each variable that the closures among its arguments refer to. It is an
instance of the declaration `written`. -/
def signature (r : Reader) (names : List (Name × Meaning)) (key : Name) (fd : FunDecl) (written : Name := key) :
    M FunDecl := do
  withHidden key written (← stub r names fd)

/-- Runs `x`, which reads a default value of a declaration in the pass that checks each. The functions
that a `lambda` in it makes are checked where that value is (#2504). -/
def holdingFunctions {α : Type} (x : M α) : M α := do
  let before := (← get).holding
  modify fun st => { st with holding := some [] }
  let a ← x
  let held := (← get).holding.getD []
  modify fun st => { st with holding := before }
  if held.isEmpty then return a
  let (f, _) ← declareCheck "" .used []
  modify fun st => { st with
    extra := st.extra ++ [.expr (.call f [])], checks := { st.checks with held := (f, held) :: st.checks.held } }
  pure a

/-- Copies the decorators of `key` in the scope of `names` to the name in the program that `place` gives. -/
def copyDecorators (r : Reader) (key : Name) (names : List (Name × Meaning)) (own : Bool) (place : Program → Name) : M Unit := do
  let source := (← get).source
  if let some ds := source.decorators.lookup key then
    let struct := source.structs.any (·.name == key)
    let ds ← ds.filterMapM (namedLevels r { names, within := declScope key, static := true } own struct)
    let at_ := place (← get).out
    -- These take the place of the mark of its extension, which was there before its turn.
    modify fun st => { st with out := { st.out with
      decorators := st.out.decorators.filter (fun (k, ds) => k != at_ || (extensionIn ds).isNone) ++ [(at_, ds)] } }

/-- Copies the markers of the parameters `ps` of `key` in the scope of `names` to the name in the program that `place`
gives, unless they are there. -/
def copyMarkers (r : Reader) (key : Name) (ps : List Param) (names : List (Name × Meaning)) (place : Program → Name) : M Unit := do
  let out := (← get).out
  if let some m := ((← get).source.markers.lookup key).filter fun _ => (out.markers.lookup (place out)).isNone then
    let m ← seeing key <| withSlotMarkers r { names, within := declScope key } ps m
    modify fun st =>
      let m := { m with refs := m.refs.map fun (x, os) => (x, markedOrigin st names ps os) }
      { st with out := { st.out with markers := st.out.markers ++ [(place st.out, m)] } }

/-- Copies the decorators of `key`, unless `decorated` says that it has them, and the default values and the markers of its
parameters `ps`, to `key'`, in the scope of `names`. A default value is computed there as a
constant is (`defaultValue`), so it may name no parameter before its own. `place`
gives the name in the program for `key'`. What it needs is noted as a part of the
declaration `site`, if that is given. -/
def copyDefaults (r : Reader) (key key' : Name) (ps : List Param) (names : List (Name × Meaning))
    (own : Bool := false) (site : Option Site := none) (place : Program → Name := (countedKey · key')) (decorated : Bool := true) :
    M Unit := do
  let noted {α : Type} (x : Name) (read : M α) : M α := site.elim read fun s => noting s (defaultPart x) read
  let source := (← get).source
  copyMarkers r key ps names place
  if decorated then copyDecorators r key names own place
  let some ds := source.defaults.lookup key | pure ()
  if own && (namedByDefaults source 1000 [] ds).contains (baseName key) then
    noted ((ds.head?).elim "" (·.1)) do addExtra (.expr (.call (← marked (.recursiveStruct key)) []))
    return
  let ds ← seeing key <| ds.mapM fun (x, e) => do
    let some p := ps.find? (·.name == x) | pure (x, e)
    let earlier := ps.takeWhile (·.name != x)
    let sc : Scope := { names := earlier.map (fun q => (q.name, .dynamic)) ++ names, within := declScope key, static := true }
    noted x do
      -- The type of `p` may ask for that of a parameter before it.
      let typed ← if asksForType (.list p.ty []) then (·.params) <$> stub r names { sc.within with params := earlier } else pure []
      let value := defaultValue r { sc with within := { sc.within with params := typed } } p e own
      pure (x, ← if own && site.isSome then holdingFunctions value else value)
  modify fun st => { st with out := { st.out with defaults := st.out.defaults ++ [(place st.out, ds)] } }

/-- The declaration of the struct `sd` whose default values have the key
`key`. -/
def memberSite (sd : StructDecl) (key : Name) : Site :=
  let named (x : Name) (n : Nat) : Bool := key == sd.name ++ "." ++ overloadName x n
  match sd.methods.zipIdx.find? fun (fd, j) =>
      named fd.name ((sd.methods.take j).countP (·.name == fd.name)) with
  | some (_, j) => .method sd.name j
  | none => .init sd.name (((List.range sd.replacedInits.length).find? (named "__init__")).elim 0 (· + 1))

/-- The type `t` with `self` for the struct `s`, which keeps its origins, as those of an initializer whose `self`
names the places of other parameters (`MojoGrimoire.Parse.withPlaces`). -/
def withSelfTy (s : Name) (self : Name) (t : Ty) : Ty := match t with
  | .struct u => if heldStruct u == s then .struct (heldName self (heldParts u).2) else t
  | _ => t

/-- The declaration `fd` of the struct `s` with the type `self` for each
parameter of the type `s`, such as the receiver (`withSelfTy`). -/
def withSelf (s : Name) (fd : FunDecl) (self : Name := "Self") : FunDecl :=
  { fd with params := fd.params.map fun p => { p with ty := withSelfTy s self p.ty } }

/-- The method `fd` of the struct `s` with its receiver of the type `Self`. -/
def ofSelf (s : Name) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p =>
      if p.name == "self" then { p with ty := withSelfTy s "Self" p.ty } else p }

/-- The name of the type of the receiver where the names `env` surround the
struct `x`: `Self`, but in a closure that is the struct around it. -/
def selfName (env : Env) (x : Name) : Name := if (env.names.lookup "Self").isSome then x else "Self"

/-- How the program calls the values whose types the struct `x` was given in
brackets (`calledNames`), the types with parameters among its arguments too (`withOwnTypes`). -/
def calledIn (x : Name) : M (List (Name × Meaning)) := do
  let st ← get
  pure (match st.structs.lookup x with
    | some (s, params) => calledNames ((signature? st.source s).getD {}) params ++ params.filter (·.1.startsWith calledPrefix)
    | none => [])

end MojoGrimoire.Comptime
