import MojoGrimoire.Comptime.SignatureClaims
import MojoGrimoire.Comptime.ClaimedEnds
import MojoGrimoire.Comptime.Requirements
import MojoGrimoire.Comptime.HeldMembers
import MojoGrimoire.Comptime.GivenMembers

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
  let outer := if (source.extensionOf o.markerKey).isSome then [] else outer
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
`@fieldwise_init` gives, which is an error whatever stands in brackets. The
claims `facts` of the struct are known to hold in them. -/
def withInits (r : Reader) (sd done : StructDecl) (inits : List Own) (facts : List Claim) : M StructDecl := do
  let names := [("Self", Meaning.type (.struct sd.name))]
  let sites := ((sd.replacedInits.zipIdx 1).filter (·.1.name == "__init__")).map (·.2)
  let mut signatures : List FunDecl := []
  for (o, k) in inits.zipIdx do
    let fd := ofSelf sd.name o.source
    let facts ← signatureFacts r o.key (o.params ++ names) o.sig facts
    let sig ← stub r (o.params ++ names) fd (.init sd.name (sites.getD k 0)) facts
    let tagged := o.sig != {} && !(done.fieldwiseInit && repeatsFieldwise done sig)
    signatures := signatures ++ [if tagged then taggedInit (ownTag k) sig else sig]
    if tagged then
      let key := overloadName (sd.name ++ ".__init__") k
      let m ← withSlotMarkers r { names := o.params ++ names, within := declScope key } fd.params (((← get).source.markers.lookup key).getD {})
      modify fun st => { st with out := { st.out with
        markers := st.out.markers ++ [(key, taggedMarkers { fd with params := sig.params } m)] } }
  let replacedInits ← (sd.replacedInits.zipIdx 1).mapM fun (fd, k) =>
    if fd.name == "__init__" then pure fd else stub r names (ofSelf sd.name fd) (.init sd.name k) facts
  -- One that takes the type of a literal converts literals only (`literalConversion?`).
  let ofLiterals (k : Nat) : Bool := (inits[k]?).any fun o => (o.source.params[1]?).any fun p => (literalParam? p.ty).isSome
  pure (withWrittenInits { done with replacedInits, implicitInits := done.implicitInits.filter (!ofLiterals ·) } signatures)

/-- The program that is checked. -/
def declared (r : Reader) : M Program := do
  let source := (← get).source
  let empty (sd : StructDecl) : StructDecl := if sd.trait then plainTrait source sd else
    { sd with fields := [], methods := [], init := none, deinit := none, replacedInits := [] }
  let bare (o : Own) : FunDecl := { o.source with name := o.name, params := [], result := .noneType, body := stubBody }
  let funs := ownSignatures source none source.funs
  let givers := source.extensions.filter fun e => !e.traits.isEmpty || !(headErrors source e).isEmpty
  modify fun st => { st with givers, extended := source.extendedLibrary, out :=
    { structs := source.structs.map empty, funs := funs.map bare, mark := source.mark, shown := source.shown, imported := source.imported
      cases := source.cases, decorators := source.decorators.filter fun (k, ds) =>
        k.startsWith constantKeyStart || ds.any (·.name == extendsDecorator) || source.structs.any fun sd => sd.trait && sd.name == k } }
  -- The structs with no parameters, which those of an earlier one may name.
  for sd in source.structs do
    if !sd.trait && ((signature? source sd.name).getD {}).params.isEmpty then
      let key ← instanceKey sd.name []
      modify fun st => { st with structs := (sd.name, sd.name, []) :: st.structs, instances := (key, sd.name) :: st.instances }
  -- The parameters of every declaration.
  let mut before : List (List Decl) := []
  let mut owns : List (List (Name × Meaning) × List Own × List Own) := []
  modify fun st => { st with out := { st.out with markers := traitMethodMarkers source } }
  for sd in source.structs do
    let first ← if sd.trait then pure [] else ordered do
      let sig := (signature? source sd.name).getD {}
      let params ← unknownParams r sd.name sig [] (sd.methods ++ writtenInits sd)
      modify fun st => { st with structs := (sd.name, sd.name, params) :: st.structs }
      let key ← instanceKey sd.name params
      modify fun st => { st with instances := (key, sd.name) :: st.instances }
      declareChecks
    before := before ++ [first]
  -- In a trait, `Self` is any type that has the trait.
  for sd in source.structs do
    if sd.trait then let _ ← declareBounded sd.name "Self" [sd.name]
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
    else if let some shape ← signatureShape r o.source o.sig then
      let earlier := (funs.take i).filter fun q => q.source.name == o.source.name && q.giver source == o.giver source && (q.sig != {} || o.sig != {})
      if ← earlier.anyM fun q => return (← signatureShape r q.source q.sig) == some shape then addError (.duplicate o.source.name)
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
        headsAbove (.func i)
        let facts ← if plain then pure [] else signatureFacts r o.key o.params o.sig
        noteWhole facts
        putFun i (← stub r o.params { o.source with name := o.name } (.func i) facts)
  let structFacts (sd : StructDecl) (i : Nat) : M (List Claim) := do
    let facts ← signatureFacts r sd.name ((owns[i]?).elim [] (·.1)) ((signature? source sd.name).getD {})
    noteWhole facts
    pure facts
  setFun true
  let methodStubs (sd : StructDecl) (i : Nat) (all : Bool) (facts : List Claim := []) : M (List FunDecl) := do
    let ms := ((structs[i]?).getD []).zipIdx.filter fun (o, _) => all || plainSignature o.source
    ms.mapM fun (o, j) => do
      let names := o.params ++ [("Self", Meaning.type (.struct sd.name))]
      let facts := if (source.extensionOf o.key).isSome then [] else facts
      let facts ← if all then signatureFacts r o.key names o.sig facts else pure []
      stub r names { ofSelf sd.name o.source with name := o.name } (.method sd.name j) facts
  for (sd, i) in source.structs.zipIdx do
    unless sd.trait do setStruct i { sd with methods := ← methodStubs sd i false }
  for (sd, i) in source.structs.zipIdx do
    unless sd.trait do
      headsAbove (.struct i [])
      let names := [("Self", Meaning.type (.struct sd.name))]
      let sc : Scope := { names, within := declScope sd.name, static := true, facts := ← structFacts sd i }
      let fields ← sd.fields.mapM fun (f, t) => do
        pure (f, ← noting (.fields sd.name) f <| seeing sd.name do storedField sd.name sd f (← readFieldTy (r.ty sc) f t))
      let outer := (((← get).structs.lookup sd.name).map (·.2)).getD []
      let twice ← repeatedFields ((source.structs[i]?).getD sd) (outer.map (·.1))
      -- The conditions of its head have their errors at the turn of the struct.
      let around ← takeExtra
      let sd := withGivenValues source (← conditioned r sd.name sd outer)
      let checks ← ordered (declareChecks sd.name)
      around.forM addExtra
      before := before.set i ((before[i]?).getD [] ++ checks)
      for (o, k) in ((structs[i]?).getD []).zipIdx do
        modify fun st => if (st.keptMethods.lookup (sd.name, k)).isNone then st else { st with keptMethods := ((sd.name, k), o.name) :: st.keptMethods }
      setStruct i { sd with
        fields := fields ++ twice, methods := ← methodStubs sd i false, init := none, deinit := sd.deinit.map fun _ => stubBody, replacedInits := [] }
  for (sd, i) in source.structs.zipIdx do
    unless sd.trait do
      headsAbove (.struct i [])
      let ms := (structs[i]?).getD []
      let facts ← structFacts sd i
      let inits ← withInits r sd ((← get).out.structs.getD i sd) (((owns[i]?).map (·.2.2)).getD []) facts
      let methods ← methodStubs sd i true facts
      let statics := (ms.zipIdx.filter (sd.staticAt ·.2)).map fun (o, k) =>
        overloadName o.name ((ms.take k).countP (·.name == o.name))
      let some done := (← get).out.structs[i]? | pure ()
      setStruct i { done with
        init := inits.init, replacedInits := inits.replacedInits, implicitInits := inits.implicitInits, methods, statics }
      tellOpenInits sd.name sd
      tellStarredInits sd.name
  setFun false
  -- The constants, the default values, the claims and the bodies.
  repeatedConstants
  for sd in source.structs do
    for tr in if sd.trait then [sd] else conformedTraits source sd do
      if let some x := repeatedMember source tr [] then
        let _ ← declareCheck tr.name (.twice sd.name) [← errorStmt (.duplicate x)]
  let mut order : List Decl := []
  let decls := if source.order.isEmpty then
      (source.structs.zipIdx.map fun (sd, i) => Decl.struct i sd.defaultMembers) ++
        (List.range source.funs.length).map .func
    else source.order
  -- What stands inside a body comes before the declaration.
  let body (slot : Slot) (fd : FunDecl) (names : List (Name × Meaning)) (facts : List Claim)
      (own : List Name) : M (List Decl) := ordered do
    modify fun st => { st with own }
    refuseKept r slot names fd
    readTask r { slot, source := fd, names := bodyNames fd names, facts }
    refuseClaimed r slot names facts fd
  modify fun st => { st with headed := [] }
  let mut starts : List (Nat × Nat) := []
  for (d, at_) in checkedOrder source givers decls do
    starts := starts ++ [(at_, order.length)]
    bodyTurn d at_
    order := order ++ (← ordered (declaredConstants r none [] (·.before == at_)))
    match d with
    | .struct i _ =>
      order := order ++ (before[i]?).getD []
      let some sd := source.structs[i]? | pure ()
      let names := (← calledIn sd.name) ++ [("Self", Meaning.type (.struct sd.name))]
      let (outer, ms, is) := (owns[i]?).getD ([], [], [])
      let ownOf (x : Name) : List (Name × Meaning) :=
        (((is ++ ms).find? (·.markerKey == x)).map (·.params)).getD [] ++ names
      -- What a trait gives its parameters.
      let given := source.defaults.filterMap fun (x, _) =>
        if sd.trait && x.startsWith (sd.name ++ ".") then some (x, x, (defaultParams source x).1) else none
      let self := [("Self", Meaning.type (.struct (selfOf sd.name)))]
      order := order ++ (← ordered do
        if sd.trait then
          declaredConstants r (some sd.name) self fun _ => true
          caught (declaredNames r sd (conformedTraits source sd)) fun _ => pure ()
        for (x, key, ps) in given do copyDefaults r key x ps self true (memberSite sd x)
        declareChecks sd.name (.member sd.name sd.methods.length))
      if sd.trait then
        for (o, k) in (ownSignatures source (some sd.name) sd.methods).zipIdx do
          if sd.requires o.source || o.source.params.any (·.conv == .out) then continue
          let fd := FunDecl.renameStruct sd.name (selfOf sd.name) o.source
          let names := (← calledIn sd.name) ++ self
          -- Only a method can end its receiver, so that this one is a method
          -- of the type that stands for `Self`.
          if fd.params.any (·.conv == .deinit) && plainSignature o.source && o.sig == {} then
            let s := (← get).out.structs.findIdx (·.name == selfOf sd.name)
            let some of := (← get).out.structs[s]? | continue
            let j := of.methods.findIdx fun g => g.name == fd.name && g.params == fd.params
            setStruct s { of with required := of.required.filter (· != fd.name) }
            order := order ++ (← body (.method s j) fd names [] [])
            continue
          let mut params : List (Name × Meaning) := []
          params ← unknownParams r o.key o.sig self
          order := order ++ (← ordered declareChecks)
          let made ← stub r (params ++ self) { fd with name := defaultName sd.name fd.name k }
          let j := (← get).out.funs.length
          modify fun st => { st with out := { st.out with funs := st.out.funs ++ [made] } }
          copyDefaults r o.key made.name [] self
          let facts ← declaredClaims r o.key o.sig params self [] fd.params
          order := order ++ (← body (.func j) fd (params ++ calledNames o.sig params ++ names) facts (params.map (·.1)))
          order := order ++ (← ordered declareChecks) ++ [.func j]
      else
        let sig := (signature? source sd.name).getD {}
        order := order ++ (← ordered do
          declaredConstants r (some sd.name) names fun _ => true
          let (traits, conformed) ← possibleTraits r sd
          declaredBounds r sd.name sig fun _ => true
          declareDoubles sd
          declaredMembers r sd conformed
          declaredIteration sd traits
          declaredRequirements r sd ms conformed
          declaredConformances r sd
          declaredGiven r sd
          declareChecks sd.name (.promised sd.name)
          declaredFields r sd
          declareChecks sd.name
          for x in declaredKeys source do
            if x == sd.name || x.startsWith (sd.name ++ ".") then
              copyDefaults r x x (defaultParams source x).1 (ownOf x) true (memberSite sd x))
        let facts ← declaredClaims r sd.name sig outer [] []
        let places := (sd.replacedInits.zipIdx.filter (·.1.name == "__init__")).map fun (_, k) => Slot.replaced i k
        for (o, slot) in is.zip (places ++ [.init i]) do
          let facts ← declaredClaims r o.key o.sig o.params names facts o.source.params
          order := order ++ (← body slot o.source (o.params ++ calledNames o.sig o.params ++ names) facts (o.params.map (·.1)))
        if let some b := sd.deinit then
          let key := methodCallee sd.name "__deinit__"
          let facts ← declaredClaims r key ((signature? source key).getD {}) [] names facts
          order := order ++ (← body (.deinit i) (deinitDecl sd.name b) names facts [])
        for (o, k) in ms.zipIdx do
          let facts := if ← besideCondition sd.name sig o.sig o.key then [] else facts
          let facts ← declaredClaims r o.key o.sig o.params names facts o.source.params
          declaredBounds r sd.name o.sig fun _ => true
          if ← refuseSplit [("Self.", sig), ("", o.sig)] o.source then order := order ++ (← ordered declareChecks)
          order := order ++ (← body (.method i k) o.source (o.params ++ calledNames o.sig o.params ++ names) facts (o.params.map (·.1)))
        order := order ++ (← ordered declareChecks)
        modify fun st => { st with unproven := "" }
      order := order ++ [d]
    | .func i =>
      order := order ++ (beforeFuns[i]?).getD []
      let some o := funs'[i]? | pure ()
      noteTurn o.source.name
      let facts ← declaredClaims r o.key o.sig o.params [] [] o.source.params
      noteWhole facts
      declaredBounds r o.source.name o.sig fun x =>
        timesNamed ("\n".intercalate (Print.funLines 0 o.source)) x > 0 || timesNamed source.print o.source.name > 1
      let _ ← refuseSplit [("", o.sig)] o.source
      let nth (fds : List FunDecl) (y : Name) := (fds.take i).countP (·.name == y)
      copyDefaults r (overloadName o.source.name (nth source.funs o.source.name))
        (overloadName o.name (nth (← get).out.funs o.name)) o.source.params o.params true (some (.func i))
      order := order ++ (← ordered declareChecks)
      order := order ++ (← body (.func i) o.source (o.params ++ calledNames o.sig o.params) facts (o.params.map (·.1)))
      order := order ++ [d]
  order := textOrder givers starts order ++ (← ordered (declaredConstants r none [] (·.before ≥ decls.length)))
  settleConversions r [] (pure ()) roundLimit
  let out := (← get).out
  let hasStruct (i : Nat) := order.any fun | .struct j _ => i == j | _ => false
  let hasFun (i : Nat) := order.any fun | .func j => i == j | _ => false
  let restStructs := (out.structs.zipIdx.filter fun (_, i) => !hasStruct i).map fun (sd, i) =>
    Decl.struct i sd.defaultMembers
  let restFuns := ((List.range out.funs.length).filter (!hasFun ·)).map Decl.func
  pure { out with order := order ++ restStructs ++ restFuns }

end MojoGrimoire.Comptime
