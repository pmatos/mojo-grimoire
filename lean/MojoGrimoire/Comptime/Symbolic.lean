import MojoGrimoire.Comptime.Requirements

/-!
A program with compile-time code as a program without it that is valid, up
to the errors that only values tell, just when it is.

Each declaration stands in it once, as written, whether `main` reaches it or
not: a type parameter as its archetype, a type of which only the bounds are
known, and any other parameter as an unknown value of its type. A declaration
with other values, `f[3]` or `Box[Int]`, stands with its signature alone,
since its body is checked once for all. So an error in a body is reported
where the body is written, and for no call of it
(`tests/sweep/comptime-params/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The values that stand for the parameters in brackets `sig` of the
declaration `key`, where `outer` are the names in scope. The archetypes of
the types come next in the order of the program. -/
def unknownParams (r : Reader) (key : Name) (sig : CtSig) (outer : List (Name × Meaning)) :
    M (List (Name × Meaning)) := do
  let mut bound : List (Name × Meaning) := []
  let plain := sig.params.filter (·.kind == .either)
  if let some p := (plain.dropWhile (·.default.isNone)).find? (·.default.isNone) then
    addError (.invalidParameter p.name)
  for p in sig.params do
    let sc : Scope := { names := bound ++ outer, within := declScope key, static := true }
    if bound.any (·.1 == p.name) then addError (.duplicate p.name)
    let t ← caught (paramTy r sc p) fun e => do
      addError e
      pure (some .int)
    let m ← match t with
      | none => do
        let bounds ← boundsOf r sc p
        if p.bounds.isEmpty then addError (.invalidParameter p.name)
        let i := (← get).out.structs.length
        let sd ← declareBounded key p.name bounds
        modify fun st => { st with out := { st.out with order := st.out.order ++ [Decl.struct i sd.defaultMembers] } }
        pure (Meaning.type (.struct sd.name))
      | some t => if t == dtypeTy then pure (.value (dtypeValue ("$" ++ p.name)) t) else do
        let lanes := t == lengthTy
        let t := if p.kind == .variadic then .list t else if lanes then .int else t
        addExtra (.decl s!"check__{p.name}" t none)
        -- The values of a variadic parameter are no list: a use makes them.
        pure (.value (← symbolFor (unknownNorm t p.name) t)
          (if p.kind == .variadic then .unknown else if lanes then lengthTy else settledTy t))
    bound := bound ++ [(p.name, m)]
  pure bound

/-- The claims of the signature `sig`, whose parameters are `bound`, after the
checks of its default values and of the claims, which may not name an argument
of the function, one of `args`. -/
def declaredClaims (r : Reader) (key : Name) (sig : CtSig) (bound outer : List (Name × Meaning))
    (facts : List Claim) (args : List Param := []) : M (List Claim) := do
  let sc : Scope := { names := bound ++ outer, within := declScope key, static := true, facts }
  for (p, i) in sig.params.zipIdx do
    if let some e := p.default then
      let sc := { sc with names := bound.take i ++ outer }
      let _ ← caught (argumentFor r sc sc p e) fun e => do
        addError e
        pure (.type .unknown)
  let claims ← sig.claims.mapM fun c => do
    let args ← args.mapM fun p => do pure { p with ty := ← r.ty sc p.ty }
    let c ← r.expr { sc.dynamics (args.map (·.name)) with within := { sc.within with params := args } } c
    addExtra (.ifElse c [.pass] [])
    conditionClaim c
  pure (← withFacts r sc claims).facts

/-- Declares a function that holds the statements that check what stands in no
body, if there are any, next in the order of the program. They are of the
declaration `owner`, which names the function when it is of a file that the
main one imports (`importedCheck`). -/
def declareChecks (owner : Name := "") : M Unit := do
  let ss ← takeExtra
  if ss.isEmpty then return
  modify fun st =>
    let i := st.out.funs.length
    let mark := st.source.mark
    let name := if isImported mark owner then importedCheck mark owner i else s!"checks__v{i}"
    let fd : FunDecl := ⟨name, [], .noneType, ss, none, false⟩
    { st with out := { st.out with funs := st.out.funs ++ [fd], order := st.out.order ++ [.func i] } }

/-- Runs `x`, which checks something of the declaration `owner`. When it is of
a file that the main one imports, the constants that it computes are forgotten
again, so that whatever else uses one also stands for what its value calls:
the main file may not reach `owner` (`flowPart`). -/
def forgetting (owner : Name) (x : M Unit) : M Unit := do
  let st ← get
  x
  if isImported st.source.mark owner then modify fun st' => { st' with computed := st.computed }

/-- Checks the value `m` of the constant `c` against the traits that bound it,
if it is a type. -/
def checkBounded (c : CtConst) (m : Meaning) : M Unit := do
  let some ks := memberBounds (← get).source c | return
  let out := (← get).out
  match m with
  | .type t => if let some k := ks.find? (!meetsBound out t ·) then addError (.typeMismatch (.struct k) t)
  | .value _ t => addError (.typeMismatch (.struct "AnyType") t)
  | _ => pure ()

/-- Checks the constants of the declaration `owner`, or of the file, that
`chosen` tells. -/
def declaredConstants (r : Reader) (owner : Option Name) (names : List (Name × Meaning))
    (chosen : CtConst → Bool) : M Unit := do
  for c in (← get).source.constants do
    if c.owner == owner && chosen c then
      let name := owner.elim c.name (· ++ "." ++ c.name)
      let sc : Scope := { names, within := declScope name, static := true }
      if c.sig.params.isEmpty then
        for x in c.name.splitOn ", " do
          forgetting (owner.getD x) <| caught (do
            if let some m ← constantOf owner (owner.elim "" (· ++ ".")) names x then
              checkBounded c (← force r sc m)
            else if owner.isSome && (memberBounds (← get).source c).isNone then
              -- A name of nothing comes after the errors of all types.
              let out := (← get).out
              let named := if c.bounds.isEmpty then (Ty.structNames c.ty).filter (nameParts · |>.isNone) else c.bounds
              let unknown := named.findSome? fun k => (nameError out false k).filter (· matches .unknownVariable _)
              match unknown, owner with
              | some e, some k => modify fun st => { st with late := st.late ++ [⟨k, e⟩] }
              | _, _ => addExtra (.decl s!"check__{x}" (← r.ty sc c.ty) none)) addError
      else
        let params ← unknownParams r name c.sig names
        if let some e := c.value then
          caught (do
            let sc := { sc with names := params ++ names }
            let t ← if c.ty == .unknown then pure c.ty else r.ty sc c.ty
            let _ ← r.meaning sc t e) addError
      declareChecks (owner.getD c.name)

/-- The functions `fds` of the struct `owner`, or of the file, with their
signatures in brackets. One of several of a name that has such a signature
gets a name of its own. -/
def ownSignatures (source : Program) (owner : Option Name) (fds : List FunDecl) : List Own :=
  fds.zipIdx.map fun (fd, i) =>
    let key := signatureKey owner fd.name ((fds.take i).countP (·.name == fd.name))
    let sig := (signature? source key).getD {}
    let many := fds.countP (·.name == fd.name) > 1
    { source := fd, key, sig, name := if many && sig != {} then s!"{fd.name}__of{i}" else fd.name }

/-- The method `fd` of the struct `s` with its receiver of the type `Self`. -/
def ofSelf (s : Name) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p =>
      if p.name == "self" && p.ty == .struct s then { p with ty := .struct "Self" } else p }

/-- Runs `x`, and gives the declarations that it puts next in the order. -/
def ordered (x : M Unit) : M (List Decl) := do
  x
  modifyGet fun st => (st.out.order, { st with out := { st.out with order := [] } })

/-- The program that is checked. -/
def declared (r : Reader) : M Program := do
  let source := (← get).source
  let empty (sd : StructDecl) : StructDecl := if sd.trait then plainTrait source sd else
    { sd with fields := [], methods := [], init := none, deinit := none, replacedInits := [] }
  let bare (o : Own) : FunDecl := { o.source with name := o.name, params := [], result := .noneType, body := stubBody }
  let funs := ownSignatures source none source.funs
  modify fun st => { st with out :=
    { structs := source.structs.map empty, funs := funs.map bare, mark := source.mark, imported := source.imported
      cases := source.cases } }
  -- The parameters of every declaration.
  let mut before : List (List Decl) := []
  let mut owns : List (List (Name × Meaning) × List Own) := []
  for sd in source.structs do
    let first ← if sd.trait then pure [] else ordered do
      let sig := (signature? source sd.name).getD {}
      let params ← unknownParams r sd.name sig []
      modify fun st => { st with structs := (sd.name, sd.name, params) :: st.structs }
      let key ← instanceKey sd.name params
      modify fun st => { st with instances := (key, sd.name) :: st.instances }
      if let some x := (sd.fields.map (·.1) ++ sd.methods.map (·.name)).find? (params.lookup · |>.isSome) then
        addError (.duplicate x)
      declareChecks
    before := before ++ [first]
  -- In a trait, `Self` is any type that has the trait.
  for sd in source.structs do
    if sd.trait then let _ ← declareBounded sd.name "Self" [sd.name]
  let mut structs : List (List Own) := []
  let mut inits : List ((Name × Nat) × CtSig × List (Name × Meaning)) := []
  for ((sd, i), first) in source.structs.zipIdx.zip before do
    let outer := (((← get).structs.lookup sd.name).map (·.2)).getD []
    let mut ms : List Own := []
    let mut decls := first
    if !sd.trait then
      for k in List.range sd.replacedInits.length do
        if let some sig := openInit? source sd k then
          let params ← unknownParams r (initKey sd k) sig [("Self", Meaning.type (.struct sd.name))]
          inits := inits ++ [((sd.name, k), sig, params)]
          let more ← ordered declareChecks
          decls := decls ++ more
      for (o, k) in (ownSignatures source (some sd.name) sd.methods).zipIdx do
        let names := [("Self", Meaning.type (.struct sd.name))]
        let params ← unknownParams r o.key o.sig names
        if let some x := (params.map (·.1) ++ o.source.params.map (·.name)).find? (outer.lookup · |>.isSome) then
          if o.sig != {} || outer.any (·.1 == x) then addError (.duplicate x)
        if let some a := o.source.params.find? (params.lookup ·.name |>.isSome) then addError (.duplicate a.name)
        if o.sig != {} then
          let key ← instanceKey s!"{sd.name}.{o.source.name}#{k}" params
          modify fun st => { st with instances := (key, o.name) :: st.instances }
        let more ← ordered declareChecks
        decls := decls ++ more
        ms := ms ++ [{ o with params }]
    structs := structs ++ [ms]
    owns := owns ++ [(outer, ms)]
    before := before.set i decls
  let mut funs' : List Own := []
  let mut beforeFuns : List (List Decl) := []
  for (o, i) in funs.zipIdx do
    let mut params : List (Name × Meaning) := []
    params ← unknownParams r o.key o.sig []
    if let some a := o.source.params.find? (params.lookup ·.name |>.isSome) then addError (.duplicate a.name)
    let key ← instanceKey s!"{o.source.name}#{i}" params
    modify fun st => { st with instances := (key, o.name) :: st.instances }
    beforeFuns := beforeFuns ++ [← ordered declareChecks]
    funs' := funs' ++ [{ o with params }]
  -- The signatures: first those that need no value.
  let putFun (i : Nat) (fd : FunDecl) : M Unit :=
    modify fun st => { st with out := { st.out with funs := st.out.funs.set i fd } }
  let setFun (plain : Bool) : M Unit := do
    for (o, i) in funs'.zipIdx do
      if plainSignature o.source == plain then
        putFun i (← stub r o.params { o.source with name := o.name })
  setFun true
  for (sd, i) in source.structs.zipIdx do
    unless sd.trait do
      let names := [("Self", Meaning.type (.struct sd.name))]
      let sc : Scope := { names, within := declScope sd.name, static := true }
      let fields ← sd.fields.mapM fun (f, t) => do pure (f, ← storedType (← r.ty sc t))
      let own := (((← get).structs.lookup sd.name).map (·.2)).getD []
      let sd ← conditioned r sd.name sd own
      for (o, k) in ((structs[i]?).getD []).zipIdx do
        modify fun st => if (st.kept.lookup (sd.name, k)).isNone then st else { st with kept := ((sd.name, k), o.name) :: st.kept }
      setStruct i { sd with
        fields, methods := [], init := none, deinit := sd.deinit.map fun _ => stubBody, replacedInits := [] }
  for (sd, i) in source.structs.zipIdx do
    unless sd.trait do
      let names := [("Self", Meaning.type (.struct sd.name))]
      let ms := (structs[i]?).getD []
      let init ← (sd.init.map (ofSelf sd.name)).mapM (stub r names)
      let replacedInits ← (sd.replacedInits.map (ofSelf sd.name)).zipIdx.mapM fun (fd, k) =>
        stub r (((inits.lookup (sd.name, k)).elim [] (·.2)) ++ names) fd
      let methods ← ms.mapM fun o => stub r (o.params ++ names) { ofSelf sd.name o.source with name := o.name }
      let statics := sd.statics ++ (ms.filter fun o => sd.statics.contains o.source.name).map (·.name)
      let some done := (← get).out.structs[i]? | pure ()
      setStruct i { done with init, replacedInits, methods, statics := statics.eraseDups }
  setFun false
  -- The constants, the default values, the claims and the bodies.
  let mut order : List Decl := []
  let decls := if source.order.isEmpty then
      (source.structs.zipIdx.map fun (sd, i) => Decl.struct i sd.defaultMembers) ++
        (List.range source.funs.length).map .func
    else source.order
  let body (slot : Slot) (fd : FunDecl) (names : List (Name × Meaning)) (facts : List Claim)
      (own : List Name) : M Unit := do
    modify fun st => { st with own }
    forgetting ((slot.owner (← get).out).getD "") (readTask r ⟨slot, fd, bodyNames fd names, facts⟩)
  for (d, at_) in decls.zipIdx do
    order := order ++ (← ordered (declaredConstants r none [] (·.before == at_)))
    match d with
    | .struct i _ =>
      order := order ++ (before[i]?).getD []
      let some sd := source.structs[i]? | pure ()
      let names := [("Self", Meaning.type (.struct sd.name))]
      let (outer, ms) := (owns[i]?).getD ([], [])
      -- What a trait gives its parameters.
      let given := source.defaults.filterMap fun (x, _) =>
        if sd.trait && x.startsWith (sd.name ++ ".") then some (x, x, (defaultParams source x).1) else none
      let self := [("Self", Meaning.type (.struct (selfOf sd.name)))]
      order := order ++ (← ordered do
        if sd.trait then
          declaredConstants r (some sd.name) self fun _ => true
          caught (declaredNames r sd (conformedTraits source sd)) fun _ => pure ()
        for (x, key, ps) in given do copyDefaults r key x ps self true
        declareChecks)
      if sd.trait then
        for (o, k) in (ownSignatures source (some sd.name) sd.methods).zipIdx do
          if sd.requires o.source || o.source.params.any (·.conv == .out) then continue
          let fd := FunDecl.renameStruct sd.name (selfOf sd.name) o.source
          -- Only a method can end its receiver, so that this one is a method
          -- of the type that stands for `Self`.
          if fd.params.any (·.conv == .deinit) && plainSignature o.source && o.sig == {} then
            let s := (← get).out.structs.findIdx (·.name == selfOf sd.name)
            let some of := (← get).out.structs[s]? | continue
            let j := of.methods.findIdx fun g => g.name == fd.name && g.params == fd.params
            setStruct s { of with required := of.required.filter (· != fd.name) }
            body (.method s j) fd self [] []
            continue
          let mut params : List (Name × Meaning) := []
          params ← unknownParams r o.key o.sig self
          order := order ++ (← ordered declareChecks)
          let made ← stub r (params ++ self) { fd with name := defaultName sd.name fd.name k }
          let j := (← get).out.funs.length
          modify fun st => { st with out := { st.out with funs := st.out.funs ++ [made] } }
          copyDefaults r o.key made.name [] self
          let facts ← declaredClaims r o.key o.sig params self [] fd.params
          body (.func j) fd (params ++ self) facts (params.map (·.1))
          order := order ++ (← ordered declareChecks) ++ [.func j]
      else
        let sig := (signature? source sd.name).getD {}
        order := order ++ (← ordered do
          declaredConstants r (some sd.name) names fun _ => true
          let traits ← possibleTraits r sd
          declaredNames r sd traits
          declaredBounds r sd.name sig fun _ => true
          (← doubleDefaults sd).forM (addLate sd)
          declaredMembers r sd traits
          declaredFields r sd
          declaredRequirements r sd ms traits
          declaredConformances r sd
          for x in declaredKeys source do
            if x == sd.name || x.startsWith (sd.name ++ ".") then copyDefaults r x x (defaultParams source x).1 names true)
        let facts ← declaredClaims r sd.name sig outer [] []
        for (fd, k) in sd.replacedInits.zipIdx do
          if let some (sig, params) := inits.lookup (sd.name, k) then
            let facts ← declaredClaims r (initKey sd k) sig params names facts fd.params
            body (.replaced i k) fd (params ++ names) facts (params.map (·.1))
          else if fd.name == "__init__" then body (.replaced i k) fd names facts []
        if let some fd := sd.init then body (.init i) fd names facts []
        if let some b := sd.deinit then body (.deinit i) (deinitDecl sd.name b) names facts []
        for (o, k) in ms.zipIdx do
          let facts ← declaredClaims r o.key o.sig o.params names facts o.source.params
          declaredBounds r sd.name o.sig fun _ => true
          body (.method i k) o.source (o.params ++ names) facts (o.params.map (·.1))
        order := order ++ (← ordered declareChecks)
      order := order ++ [d]
    | .func i =>
      order := order ++ (beforeFuns[i]?).getD []
      let some o := funs'[i]? | pure ()
      let facts ← declaredClaims r o.key o.sig o.params [] [] o.source.params
      declaredBounds r o.source.name o.sig fun x =>
        timesNamed ("\n".intercalate (Print.funLines 0 o.source)) x > 0 || timesNamed source.print o.source.name > 1
      let nth (fds : List FunDecl) (y : Name) := (fds.take i).countP (·.name == y)
      copyDefaults r (overloadName o.source.name (nth source.funs o.source.name))
        (overloadName o.name (nth (← get).out.funs o.name)) o.source.params o.params true
      order := order ++ (← ordered declareChecks)
      body (.func i) o.source o.params facts (o.params.map (·.1))
      order := order ++ [d]
  order := order ++ (← ordered (declaredConstants r none [] (·.before ≥ decls.length)))
  let out := (← get).out
  let hasStruct (i : Nat) := order.any fun | .struct j _ => i == j | _ => false
  let hasFun (i : Nat) := order.any fun | .func j => i == j | _ => false
  let restStructs := (out.structs.zipIdx.filter fun (_, i) => !hasStruct i).map fun (sd, i) =>
    Decl.struct i sd.defaultMembers
  let restFuns := ((List.range out.funs.length).filter (!hasFun ·)).map Decl.func
  pure { out with order := order ++ restStructs ++ restFuns }

end MojoGrimoire.Comptime
