import MojoGrimoire.Comptime.Inferred

/-!
The parameters in brackets of a declaration that is checked as it is declared,
for all their values, what its claims let its body use, and the error of a
second function with its name inside a function.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A statement that stands for the error `e`. -/
def errorStmt (e : CheckError) : M Stmt := do pure (.expr (.call (← marked e) []))

/-- The claim that the condition `c`, which names nothing of compile-time
code any more, makes. A chain of comparisons claims each of them. -/
def conditionClaim (c : Expr) : M Claim := do pure (claimOf (← get).table (joinChains (evaluatedCalls (← get).source c)))

/-- Adds the error `e` to what checks the current declaration. -/
def addError (e : CheckError) : M Unit := do addExtra (← errorStmt e)

/-- The values that stand for the parameters in brackets `sig` of the
declaration `key`, where `outer` are the names in scope. The archetypes of
the types come next in the order of the program. `fds` are the declarations that
may use the parameters. -/
def unknownParams (r : Reader) (key : Name) (sig : CtSig) (outer : List (Name × Meaning))
    (fds : List FunDecl := []) : M (List (Name × Meaning)) := do
  let mut bound : List (Name × Meaning) := []
  let plain := sig.params.filter (·.kind.byPosition)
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
        for k in bounds do if let some e ← r.typeError k then addError e
        if p.bounds.isEmpty then addError (.invalidParameter p.name)
        let texts := if p.kind == .variadic then packIndices p.name fds else []
        let xs := if p.kind != .variadic then [p.name] else (List.range (max 1 texts.length)).map (packSlot p.name)
        let ts ← xs.mapM fun x => do
          let i := (← get).out.structs.length
          let sd ← declareBounded (key.replace "#" "__of") x bounds
          modify fun st => { st with out := { st.out with order := st.out.order ++ [Decl.struct i sd.defaultMembers] } }
          pure (Ty.struct sd.name)
        pure (if p.kind == .variadic then .types p.name ts (if texts.isEmpty then ["0"] else texts) else .type (ts.headD .unknown))
      | some t =>
        if let .struct k := t then if ((← get).openTypes.lookup k).isSome then
          if let some e ← r.typeError k then addError e
          bound := bound ++ [(p.name, ← declareTyped s!"{key.replace "#" "__of"}__{p.name}__typed" k)]
          continue
        if let some l := literalsIn? (← get).source t then pure (.value (anyLiteral l) .unknown) else
        if t == dtypeTy && p.kind != .variadic then pure (.value (dtypeValue ("$" ++ p.name)) t) else do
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
  (if (← get).reading.isEmpty then seeing key else id) do
  let sc : Scope := { names := bound ++ outer, within := declScope key, static := true, facts }
  for (p, i) in sig.params.zipIdx do
    if let some e := p.default then
      let sc := { sc with names := bound.take i ++ outer }
      let _ ← caught (do refuseCaptures sc e; argumentFor r sc sc p e) fun e => do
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
main one imports (`importedCheck`). They have the turn `turn`. -/
def declareChecks (owner : Name := "") (turn : Turn := .file) : M Unit := do
  let ss ← takeExtra
  if ss.isEmpty then return
  let (_, i) ← declareCheck owner turn ss
  modify fun st => { st with out := { st.out with order := st.out.order ++ [.func i] } }

/-- Rejects a second function with the name `x` inside one function, the one
with the head of `fd`, when both are closures, as `closure` says of this one, or
when their parameters have the same types. One that names a parameter in brackets, of `own`,
counts as it is written. -/
def onlyOnce (r : Reader) (sc : Scope) (names : List (Name × Meaning)) (fd : FunDecl) (x : Name)
    (own : List Name) (closure : Bool) : M Unit := do
  let st ← get
  if !st.checking then return
  let around := (st.reading.head?.map (·.place st.out)).getD ""
  let ts ← fd.params.mapM fun p => do
    if own.any (mentions · (Print.tyText p.ty)) then pure p.ty else
      pure (((← stub r names { fd with params := [p] }).params.map (·.ty)).headD p.ty)
  if st.nestedTypes.any fun (a, f, us, other) => a == around && f == x && (us == ts || (closure && other)) then
    reject sc (.duplicate x)
  modify fun st => { st with nestedTypes := (around, x, ts, closure) :: st.nestedTypes }

end MojoGrimoire.Comptime
