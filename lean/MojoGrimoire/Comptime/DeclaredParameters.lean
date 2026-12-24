import MojoGrimoire.Comptime.Program

/-!
The parameters and the constants of a declaration in the program that is
checked as it is declared (`MojoGrimoire.Comptime.declared`), with what checks
their types, their default values and their claims.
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
      | some t => if t == dtypeTy && p.kind != .variadic then pure (.value (dtypeValue ("$" ++ p.name)) t) else do
        if t == dtypeTy then let _ ← runningDType r (dtypeValue NumTy.bool.dtypeName)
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
    let c ← r.expr { sc.dynamics (args.map (·.name)) with within := { sc.within with params := args } } c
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
        let same := (← get).source.constants.filter fun d => d.owner == owner && d.name == c.name
        if same.head? != some c then addError (.duplicate c.name)
        let params ← unknownParams r name c.sig names
        if let some e := c.value then
          caught (do
            let sc := { sc with names := params ++ names }
            let t ← if c.ty == .unknown then pure c.ty else r.ty sc c.ty
            let _ ← r.meaning sc t e) addError
      declareChecks (owner.getD c.name)

end MojoGrimoire.Comptime
