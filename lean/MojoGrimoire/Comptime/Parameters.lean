import MojoGrimoire.Comptime.Arguments

/-!
The parameters in brackets of a declaration that is checked as it is declared,
for all their values, what its claims let its body use, and the error of a
second function with its name inside a function.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Lets the archetype `a` of a type parameter be used as one with the trait
`k` too, which a claim gives it. -/
def widen (a k : Name) : M Unit := do
  let st ← get
  if st.widened.contains (a, k) then return
  let i := st.out.structs.findIdx (·.name == a)
  let some sd := st.out.structs[i]? | return
  let bounds := sd.conformances ++ [k]
  let wide := { boundedType st.out "" "" bounds with name := a }
  let methods := (boundMethods st.out a bounds)
  set { st with
    widened := (a, k) :: st.widened
    out := { st.out with structs := st.out.structs.set i { wide with methods, required := methods.map fun (fd : FunDecl) => fd.name } } }

/-- The scope `sc` where the claims `cs` are known too. -/
def withFacts (sc : Scope) (cs : List Claim) : M Scope := do
  let facts := knownClaims (sc.facts ++ cs)
  for (key, a, k) in (← get).conforms do
    if facts.contains (.fact key) then widen a k
  pure { sc with facts }

/-- A statement that stands for the error `e`. -/
def errorStmt (e : CheckError) : M Stmt := do pure (.expr (.call (← marked e) []))

/-- The claim that the condition `c`, which names nothing of compile-time
code any more, makes. A chain of comparisons claims each of them. -/
def conditionClaim (c : Expr) : M Claim := do pure (claimOf (← get).table (joinChains c))

/-- Adds the error `e` to what checks the current declaration. -/
def addError (e : CheckError) : M Unit := do addExtra (← errorStmt e)

/-- The values that stand for the parameters in brackets `sig` of the
declaration `key`, where `outer` are the names in scope. The archetypes of
the types come next in the order of the program. `fds` are the declarations that
may use the parameters. -/
def unknownParams (r : Reader) (key : Name) (sig : CtSig) (outer : List (Name × Meaning))
    (fds : List FunDecl := []) : M (List (Name × Meaning)) := do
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
            markers := st.out.markers ++ boundMarkers st.out sd
            structs := st.out.structs ++ [sd], order := st.out.order ++ [Decl.struct i sd.defaultMembers] } }
          pure (Ty.struct sd.name)
        pure (if p.kind == .variadic then .types p.name ts (if texts.isEmpty then ["0"] else texts) else .type (ts.headD .unknown))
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

/-- Rejects a second function with the name `x` inside one function, the one
with the head of `fd`, when both are closures, as `closure` says of this one, or
when their parameters have the same types. -/
def onlyOnce (r : Reader) (sc : Scope) (names : List (Name × Meaning)) (fd : FunDecl) (x : Name)
    (closure : Bool) : M Unit := do
  let st ← get
  if !st.checking then return
  let around := (st.reading.head?.map (·.place st.out)).getD ""
  let ts := (← stub r names fd).params.map (·.ty)
  if st.nestedTypes.any fun (a, f, us, other) => a == around && f == x && (us == ts || (closure && other)) then
    reject sc (.duplicate x)
  modify fun st => { st with nestedTypes := (around, x, ts, closure) :: st.nestedTypes }

end MojoGrimoire.Comptime
