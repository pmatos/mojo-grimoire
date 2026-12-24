import MojoGrimoire.Comptime.Program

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

/-- Adds the error `e` to what checks the current declaration. -/
def addError (e : CheckError) : M Unit := do addExtra (← errorStmt e)

/-- The values that stand for the parameters in brackets `sig` of the
declaration `key`, where `outer` are the names in scope. The archetypes of
the types come next in the order of the program. `fds` are the declarations that
may use the parameters. -/
def unknownParams (r : Reader) (key : Name) (sig : CtSig) (outer : List (Name × Meaning)) (fds : List FunDecl := []) :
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
        let texts := if p.kind == .variadic then packIndices p.name fds else []
        let xs := if p.kind != .variadic then [p.name] else (List.range (max 1 texts.length)).map (packSlot p.name)
        let ts ← xs.mapM fun x => do
          let st ← get
          let sd := boundedType st.out key x bounds
          let i := st.out.structs.length
          set { st with out := { st.out with
            structs := st.out.structs ++ [sd], order := st.out.order ++ [Decl.struct i sd.defaultMembers] } }
          pure (Ty.struct sd.name)
        pure (if p.kind == .variadic then .types p.name ts (if texts.isEmpty then ["0"] else texts) else .type (ts.headD .unknown))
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
    let c ← r.expr (sc.dynamics (args.map (·.name))) c
    addExtra (.ifElse c [.pass] [])
    conditionClaim c
  pure (← withFacts sc claims).facts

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
              let _ ← force r sc m) addError
      else
        let params ← unknownParams r name c.sig names
        if let some e := c.value then
          caught (do
            let sc := { sc with names := params ++ names }
            let t ← if c.ty == .unknown then pure c.ty else r.ty sc c.ty
            let _ ← r.meaning sc t e) addError
      declareChecks (owner.getD c.name)

/-- Whether a value of the type `t` can be destroyed: the elements of a list and of
an array too, and a value of the type of a parameter when its
bounds say so. -/
def destroyed (prog : Program) : Ty → Bool
  | .struct a => !isArchetype prog a ||
    conformsTo prog (.struct a) "Deinitable" || conformsTo prog (.struct a) "TrivialRegisterPassable"
  | .list t | .array t _ => destroyed prog t
  | _ => true

/-- Checks the struct `sd` against the constants that its traits promise: each
that has no value there needs one of its type in the struct. Each
field needs a type whose values can be destroyed. -/
def declaredPromises (r : Reader) (sd : StructDecl) : M Unit := do
  let source := (← get).source
  let self := Ty.struct sd.name
  let sc : Scope := { names := [("Self", .type self)], within := declScope sd.name, static := true }
  for tr in conformedTraits source sd do
    for c in source.constants do
      if c.owner == some tr.name && c.value.isNone then
        let wrong : CheckError := .traitConformance sd.name tr.name
        match ← memberOf self c.name with
        | none => addError wrong
        | some m => caught (do
            match ← force r sc m with
            | .value _ t => if t == c.ty || c.ty matches .struct _ | .unknown then pure () else reject sc wrong
            | _ => pure ()) fun e => if e == wrong then addError e else pure ()
  let out := (← get).out
  let some made := findStruct out sd.name | return
  if made.fields.any (!destroyed out ·.2) then
    addError (if made.deinit.isSome then .missingExplicitDestruction "self" else .recursiveStruct sd.name)

/-- Whether the types of the signature of `fd` hold nothing of compile-time
code. -/
def plainSignature (fd : FunDecl) : Bool :=
  let plain (t : Ty) := (Ty.structNames t).all fun s => (nameParts s).isNone
  plain fd.result && fd.params.all (plain ·.ty)

/-- The method `fd` of the struct `s` with its receiver of the type `Self`. -/
def ofSelf (s : Name) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p =>
      if p.name == "self" && p.ty == .struct s then { p with ty := .struct "Self" } else p }

/-- Runs `x`, and gives the declarations that it puts next in the order. -/
def ordered (x : M Unit) : M (List Decl) := do
  x
  modifyGet fun st => (st.out.order, { st with out := { st.out with order := [] } })

/-- Gives the declaration `o` of the struct `sd`, whose parameters in brackets are
`outer`, after the ones `earlier` in the source, the values of its own. `ident`
tells it from the others of the struct, and `name` is what a call of it names. -/
def declareOwn (r : Reader) (sd : StructDecl) (outer : List (Name × Meaning)) (earlier : List Own) (o : Own)
    (ident name : Name) : M Own := do
  let source := (← get).source
  let params ← unknownParams r o.key o.sig [("Self", Meaning.type (.struct sd.name))] [o.source]
  if o.repeats source (some sd.name) earlier then addError (.duplicate o.source.name)
  if let some x := (params.map (·.1) ++ o.source.params.map (·.name)).find? (outer.lookup · |>.isSome) then
    addError (.duplicate x)
  if let some a := o.source.params.find? (params.lookup ·.name |>.isSome) then addError (.duplicate a.name)
  if o.sig != {} then
    let key ← instanceKey s!"{sd.name}.{o.source.name}#{ident}" params
    modify fun st => { st with instances := (key, name) :: st.instances }
  pure { o with params, name }

/-- The struct `done` of the program with the signatures of the initializers `inits`
of the struct `sd` of the source. Those with parameters in brackets can be told
from the others (`taggedInit`), unless one repeats the initializer that
`@fieldwise_init` gives, which is an error whatever stands in brackets. -/
def withInits (r : Reader) (sd done : StructDecl) (inits : List Own) : M StructDecl := do
  let names := [("Self", Meaning.type (.struct sd.name))]
  let mut signatures : List FunDecl := []
  for (o, k) in inits.zipIdx do
    let fd := ofSelf sd.name o.source
    let sig ← stub r (o.params ++ names) fd
    let tagged := o.sig != {} && !(done.fieldwiseInit && repeatsFieldwise done sig)
    signatures := signatures ++ [if tagged then taggedInit (ownTag k) sig else sig]
    if tagged then
      let key := overloadName (sd.name ++ ".__init__") k
      let m ← withSlotMarkers r { names := o.params ++ names, within := declScope key } fd.params (((← get).source.markers.lookup key).getD {})
      modify fun st => { st with out := { st.out with
        markers := st.out.markers ++ [(key, taggedMarkers { fd with params := sig.params } m)] } }
  let replacedInits ← sd.replacedInits.mapM fun fd => if fd.name == "__init__" then pure fd else stub r names (ofSelf sd.name fd)
  pure (withWrittenInits { done with replacedInits } signatures)

/-- The program that is checked. -/
def declared (r : Reader) : M Program := do
  let source := (← get).source
  let empty (sd : StructDecl) : StructDecl := if sd.trait then plainTrait sd else
    { sd with fields := [], methods := [], init := none, deinit := none, replacedInits := [] }
  let bare (o : Own) : FunDecl := { o.source with name := o.name, params := [], result := .noneType, body := stubBody }
  let funs := ownSignatures source none source.funs
  modify fun st => { st with out :=
    { structs := source.structs.map empty, funs := funs.map bare, mark := source.mark, imported := source.imported
      cases := source.cases } }
  -- The parameters of every declaration.
  let mut before : List (List Decl) := []
  let mut owns : List (List (Name × Meaning) × List Own × List Own) := []
  for sd in source.structs do
    let first ← if sd.trait then pure [] else ordered do
      let sig := (signature? source sd.name).getD {}
      let params ← unknownParams r sd.name sig [] (sd.methods ++ writtenInits sd)
      modify fun st => { st with structs := (sd.name, sd.name, params) :: st.structs }
      let key ← instanceKey sd.name params
      modify fun st => { st with instances := (key, sd.name) :: st.instances }
      if let some x := (sd.fields.map (·.1) ++ sd.methods.map (·.name)).find? (params.lookup · |>.isSome) then
        addError (.duplicate x)
      declareChecks
    before := before ++ [first]
  let mut structs : List (List Own) := []
  for ((sd, i), first) in source.structs.zipIdx.zip before do
    let outer := (((← get).structs.lookup sd.name).map (·.2)).getD []
    let mut ms : List Own := []
    let mut is : List Own := []
    let mut decls := first
    if !sd.trait then
      for (o, k) in (ownSignatures source (some sd.name) sd.methods).zipIdx do
        let o ← declareOwn r sd outer ms o s!"{k}" o.name
        let more ← ordered declareChecks
        decls := decls ++ more
        ms := ms ++ [o]
      for (o, k) in (ownSignatures source (some sd.name) (writtenInits sd)).zipIdx do
        let o ← declareOwn r sd outer is o s!"{k}" (ownTag k)
        let more ← ordered declareChecks
        decls := decls ++ more
        is := is ++ [o]
    structs := structs ++ [ms]
    owns := owns ++ [(outer, ms, is)]
    before := before.set i decls
  let mut funs' : List Own := []
  let mut beforeFuns : List (List Decl) := []
  for (o, i) in funs.zipIdx do
    let mut params : List (Name × Meaning) := []
    params ← unknownParams r o.key o.sig [] [o.source]
    if o.repeats source none funs' then addError (.duplicate o.source.name)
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
      let fields ← sd.fields.mapM fun (f, t) => do pure (f, ← r.ty sc t)
      setStruct i { sd with
        fields, methods := [], init := none, deinit := sd.deinit.map fun _ => stubBody, replacedInits := [] }
  for (sd, i) in source.structs.zipIdx do
    unless sd.trait do
      let names := [("Self", Meaning.type (.struct sd.name))]
      let ms := (structs[i]?).getD []
      let inits ← withInits r sd ((← get).out.structs.getD i sd) (((owns[i]?).map (·.2.2)).getD [])
      let methods ← ms.mapM fun o => stub r (o.params ++ names) { ofSelf sd.name o.source with name := o.name }
      let statics := sd.statics ++ (ms.filter fun o => sd.statics.contains o.source.name).map (·.name)
      let some done := (← get).out.structs[i]? | pure ()
      setStruct i { done with init := inits.init, replacedInits := inits.replacedInits, methods, statics := statics.eraseDups }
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
      let (outer, ms, is) := (owns[i]?).getD ([], [], [])
      let ownOf (x : Name) : List (Name × Meaning) :=
        (((is ++ ms).find? (·.markerKey == x)).map (·.params)).getD [] ++ names
      -- What a trait gives its parameters, and what a struct takes from it.
      let given := source.defaults.filterMap fun (x, _) =>
        if sd.trait && x.startsWith (sd.name ++ ".") then some (x, x, (defaultParams source x).1) else none
      order := order ++ (← ordered do
        if !given.isEmpty then
          -- In a trait, `Self` is any type that has the trait.
          let self := boundedType (← get).out sd.name "Self" [sd.name]
          modify fun st => { st with out := { st.out with structs := st.out.structs ++ [self] } }
          for (x, key, ps) in given do copyDefaults r key x ps [("Self", .type (.struct self.name))] true
        for (x, key, ps) in if sd.trait then [] else inheritedKeys source sd do copyDefaults r key x ps names true
        declareChecks)
      unless sd.trait do
        let sig := (signature? source sd.name).getD {}
        order := order ++ (← ordered do
          declaredConstants r (some sd.name) names fun _ => true
          declaredPromises r sd
          for x in declaredKeys source do
            if x == sd.name || x.startsWith (sd.name ++ ".") then copyDefaults r x x (defaultParams source x).1 (ownOf x) true)
        let facts ← declaredClaims r sd.name sig outer [] []
        let places := (sd.replacedInits.zipIdx.filter (·.1.name == "__init__")).map fun (_, k) => Slot.replaced i k
        for (o, slot) in is.zip (places ++ [.init i]) do
          let facts ← declaredClaims r o.key o.sig o.params names facts o.source.params
          body slot o.source (o.params ++ names) facts (o.params.map (·.1))
        if let some b := sd.deinit then body (.deinit i) (deinitDecl sd.name b) names facts []
        for (o, k) in ms.zipIdx do
          let facts ← declaredClaims r o.key o.sig o.params names facts o.source.params
          body (.method i k) o.source (o.params ++ names) facts (o.params.map (·.1))
        order := order ++ (← ordered declareChecks)
      order := order ++ [d]
    | .func i =>
      order := order ++ (beforeFuns[i]?).getD []
      let some o := funs'[i]? | pure ()
      let facts ← declaredClaims r o.key o.sig o.params [] [] o.source.params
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
