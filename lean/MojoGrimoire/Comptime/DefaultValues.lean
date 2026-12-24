import MojoGrimoire.Comptime.FunctionTraits
import MojoGrimoire.Comptime.LiteralType
import MojoGrimoire.Parse.DefaultValues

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

/-- The default value `e` of the parameter `p`, in the scope `sc` of its
declaration: the value of a constant of the type of `p`. An error of it is the
declaration's where the pass that checks every declaration comes to it (`own`),
and otherwise one of each call that uses the value. -/
def defaultValue (r : Reader) (sc : Scope) (p : Param) (e : Expr) (own : Bool := false) : M Expr := do
  if literalDefault p.ty e then return e
  let read (t : Ty) : M Expr := do
    match ← r.meaning sc t e with
    | .value e _ => pure e
    | .type _ | .traits _ => reject sc (.typeMismatch p.ty .unknown)
    | _ => reject sc (.arityMismatch p.name 0 0)
  if !own then
    match (do read (← r.ty sc p.ty)).run (← get) with
    | .ok (e, st) => set st; return e
    | .error (.rejected why) => return .call (← marked why.error) []
    | .error e => throw e
  let out := (← get).out
  let checks := (← get).extra
  modify fun st => { st with extra := [] }
  let e ← caught (do
    let t ← r.ty sc p.ty
    if !(Ty.structNames t).any (isArchetype out) then return ← read t
    -- Whether it is a value of a type that a parameter in brackets gives is
    -- known where that has a value.
    let _ ← read (if t matches .struct _ then .unknown else t)
    symbolFor (.other s!"{sc.within.name} {p.name}") t) fun e => do
      let x ← marked e
      addExtra (.expr (.call x []))
      pure (.call x [])
  -- The value is not destroyed there, so its type need not allow it.
  modify fun st => { st with extra := if st.extra.isEmpty then checks else
    checks ++ [.ifElse (.call "Bool" [.bool false]) (st.extra ++ stubBody) []] }
  return e

/-- Whether `fd` is the initializer that makes a constant from the values of its
fields (`madeMark`). -/
def isMadeInit (fd : FunDecl) : Bool := (fd.params[1]?).any (·.ty == .struct madeMark)

/-- The name `key` of a declaration in `Program.defaults`, in the program `p`:
the last initializer of a struct counts the one that makes constants before
it. -/
def countedKey (p : Program) (key : Name) : Name :=
  match key.splitOn "." with
  | [s, m] =>
    let last := (findStruct p s).bind fun (sd : StructDecl) =>
      if sd.init.isSome && sd.earlierInits.any isMadeInit then some (sd.earlierInits.length - 1) else none
    if last.any (m == overloadName "__init__" ·) then
      s ++ "." ++ overloadName "__init__" ((last.getD 0) + 1)
    else key
  | _ => key

/-- The keys under which the program `p` keeps default values, markers and
decorators, each once. -/
def declaredKeys (p : Program) : List Name :=
  (p.defaults.map (·.1) ++ p.markers.map (·.1) ++ p.decorators.map (·.1)).eraseDups

/-- The signature of the function `fd` in the scope of the names `names`, with
a stub for its body. A type may ask for the type of a parameter before it
(`typeOfMeaning`). -/
def stub (r : Reader) (names : List (Name × Meaning)) (fd : FunDecl) : M FunDecl := do
  let after (params : List Param) : Scope :=
    { names := params.reverse.map (fun p => (p.name, .dynamic)) ++ names, within := { fd with params, body := [] }, static := true }
  let params ← fd.params.foldlM (init := []) fun (ps : List Param) p => do
    pure (ps ++ [{ p with ty := ← storedType (← r.ty (after ps) p.ty) }])
  pure { fd with params, result := ← storedType (← r.ty (after params) fd.result), body := stubBody }

/-- Copies the decorators of `key`, and the default values and the markers of its
parameters `ps`, to `key'`, in the scope of `names`. A default value is computed there as a
constant is (`defaultValue`), so it may name no parameter before its own. -/
def copyDefaults (r : Reader) (key key' : Name) (ps : List Param) (names : List (Name × Meaning))
    (own : Bool := false) : M Unit := do
  let source := (← get).source
  if let some m := source.markers.lookup key then
    modify fun st => { st with out := { st.out with markers := st.out.markers ++ [(countedKey st.out key', m)] } }
  if let some ds := source.decorators.lookup key then
    modify fun st => { st with out := { st.out with decorators := st.out.decorators ++ [(countedKey st.out key', ds)] } }
  let some ds := source.defaults.lookup key | pure ()
  if own && (namedByDefaults source 1000 [] ds).contains (baseName key) then
    addExtra (.expr (.call (← marked (.recursiveStruct key)) []))
    return
  let ds ← ds.mapM fun (x, e) => do
    let some p := ps.find? (·.name == x) | pure (x, e)
    let earlier := ps.takeWhile (·.name != x)
    let sc : Scope := { names := earlier.map (fun q => (q.name, .dynamic)) ++ names, within := declScope key, static := true }
    -- The type of `p` may ask for that of a parameter before it.
    let typed ← if asksForType (.list p.ty []) then (·.params) <$> stub r names { sc.within with params := earlier } else pure []
    pure (x, ← defaultValue r { sc with within := { sc.within with params := typed } } p e own)
  modify fun st => { st with out := { st.out with defaults := st.out.defaults ++ [(countedKey st.out key', ds)] } }

end MojoGrimoire.Comptime
