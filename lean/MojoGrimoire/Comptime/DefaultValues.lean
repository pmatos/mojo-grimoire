import MojoGrimoire.Comptime.AddedInits
import MojoGrimoire.Comptime.FunctionTraits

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
  let words := (Print.tyText p.ty).splitToList fun c => !(c.isAlphanum || c == '_')
  let isOpen := words.any fun x => x.startsWith "_" && (sc.names.lookup x).isSome
  if !own then
    let given : M Expr := do
      let t ← r.ty sc p.ty
      if !isOpen then return ← read t
      -- The value gives what the type leaves open, but not where an argument does.
      match ← r.meaning sc .unknown e with
      | .value e u => if t == u then pure e else reject sc (.typeMismatch t u)
      | _ => reject sc (.typeMismatch t .unknown)
    match given.run (← get) with
    | .ok (e, st) => set st; return e
    | .error (.rejected why) => return .call (← marked why.error) []
    | .error e => throw e
  let out := (← get).out
  let checks := (← get).extra
  modify fun st => { st with extra := [] }
  let e ← caught (do
    let t ← r.ty sc p.ty
    if !isOpen && !(Ty.structNames t).any (isArchetype out) then return ← read t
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

/-- Copies the decorators of `key`, and the default values and the markers of its
parameters `ps`, to `key'`, in the scope of `names`. A default value is computed there as a
constant is (`defaultValue`), so it may name no parameter before its own. `place`
gives the name in the program for `key'`. -/
def copyDefaults (r : Reader) (key key' : Name) (ps : List Param) (names : List (Name × Meaning))
    (own : Bool := false) (place : Program → Name := (countedKey · key')) : M Unit := do
  let source := (← get).source
  let out := (← get).out
  if let some m := (source.markers.lookup key).filter fun _ => (out.markers.lookup (place out)).isNone then
    modify fun st => { st with out := { st.out with markers := st.out.markers ++ [(place st.out, m)] } }
  if let some ds := source.decorators.lookup key then
    modify fun st => { st with out := { st.out with decorators := st.out.decorators ++ [(place st.out, ds)] } }
  let some ds := source.defaults.lookup key | pure ()
  if own && (namedByDefaults source 1000 [] ds).contains (baseName key) then
    addExtra (.expr (.call (← marked (.recursiveStruct key)) []))
    return
  let ds ← ds.mapM fun (x, e) => do
    let some p := ps.find? (·.name == x) | pure (x, e)
    let before := (ps.takeWhile (·.name != x)).map fun q => (q.name, Meaning.dynamic)
    pure (x, ← defaultValue r { names := before ++ names, within := declScope key, static := true } p e own)
  modify fun st => { st with out := { st.out with defaults := st.out.defaults ++ [(place st.out, ds)] } }

end MojoGrimoire.Comptime
