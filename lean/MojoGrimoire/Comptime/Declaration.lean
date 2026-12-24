import MojoGrimoire.Comptime.Program

/-!
What is checked of a declaration with compile-time code beside its bodies: its
parameters in brackets, its claims, its constants, and what its traits promise.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Adds the error `e` to what checks the current declaration. -/
def addError (e : CheckError) : M Unit := do addExtra (← errorStmt e)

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
        let st ← get
        let sd := boundedType st.out key p.name bounds
        let i := st.out.structs.length
        set { st with out := { st.out with
          structs := st.out.structs ++ [sd], order := st.out.order ++ [Decl.struct i sd.defaultMembers] } }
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
    let c ← r.expr (sc.dynamics (args.map (·.name))) c
    addExtra (.ifElse c [.pass] [])
    conditionClaim c
  pure (← withFacts sc claims).facts

/-- Declares a function that holds the statements that check what stands in no
body, if there are any, next in the order of the program. They are of the
declaration `owner`, which names the function when it is of a file that the
main one imports (`importedCheck`). They have the turn `turn`. -/
def declareChecks (owner : Name := "") (turn : Turn := .file) : M Unit := do
  let ss ← takeExtra
  if ss.isEmpty then return
  let (_, i) ← declareCheck owner turn ss
  modify fun st => { st with out := { st.out with order := st.out.order ++ [.func i] } }

/-- Checks the constants of the declaration `owner`, or of the file, that
`chosen` tells. -/
def declaredConstants (r : Reader) (owner : Option Name) (names : List (Name × Meaning))
    (chosen : CtConst → Bool) : M Unit := do
  for c in (← get).source.constants do
    if c.owner == owner && chosen c then
      let name := owner.elim c.name (· ++ "." ++ c.name)
      let sc : Scope := { names, within := declScope name, static := true }
      let turn := owner.elim .file (Turn.member · c.before)
      if c.sig.params.isEmpty then
        for x in c.name.splitOn ", " do
          if let some m ← constantOf owner (owner.elim "" (· ++ ".")) names x then
            let f ← checkerOf r sc m
            setTurn f turn
            modify fun st => { st with out := { st.out with
              order := st.out.order ++ (List.range st.out.funs.length).filterMap fun i =>
                if (st.out.funs[i]?).any (·.name == f) then some (Decl.func i) else none } }
      else
        let params ← unknownParams r name c.sig names
        if let some e := c.value then
          caught (do
            let sc := { sc with names := params ++ names }
            let t ← if c.ty == .unknown then pure c.ty else r.ty sc c.ty
            let _ ← r.meaning sc t e) addError
      declareChecks (owner.getD c.name) turn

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

end MojoGrimoire.Comptime
