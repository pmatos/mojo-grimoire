import MojoGrimoire.Comptime.Request

/-!
The bodies that a run of the program reaches, read one after another.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Reads the body of the task `t`, in its place. -/
def readTask (r : Reader) (t : Task) : M Unit := do
  let st ← get
  let current := st.current
  let within := match t.slot with
    | .func i => st.out.funs[i]?
    | .init s => st.out.structs[s]?.bind (·.init)
    | .deinit s => st.out.structs[s]?.map fun (sd : StructDecl) => deinitDecl sd.name []
    | .method s i => st.out.structs[s]?.bind (·.methods[i]?)
    | .replaced s i => st.out.structs[s]?.bind (·.replacedInits[i]?)
  let some within := within | outside "a body with no place"
  let owner := ((t.slot.owner st.out).bind fun x => st.structs.lookup x).elim "" (·.1)
  let types := ", ".intercalate ((t.source.params.filter (·.name != "self")).map (Print.tyText ·.ty))
  set { st with reading := t.slot :: st.reading, current := s!"{owner}.{t.source.name}({types})" }
  let body ← r.block { names := t.names, within := { within with body := [] }, facts := t.facts } t.source.body
  modify fun st => { st with out := setBody st.out t.slot body, reading := st.reading.erase t.slot, current }

/-- Reads the bodies that wait, the next one first. -/
def drain (r : Reader) : Nat → M Unit
  | 0 => outside "a program that never stops growing"
  | n + 1 => do
    let st ← get
    let t :: rest := st.pending | return
    set { st with pending := rest }
    readTask r t
    drain r n

/-- The names that the run of the code that names `names` may call, by the
bodies of the program `out`: a struct stands for its initializers, its
destructor and the methods that the language calls. -/
def mayCall (out : Program) : Nat → List Name → List Name → List Name
  | 0, seen, _ => seen
  | n + 1, seen, names =>
    let new := (names.filter (!seen.contains ·)).eraseDups
    if new.isEmpty then seen else
    let next := (out.funs.filter (new.contains ·.name)).flatMap (Stmt.blockCallNames ·.body) ++
      out.structs.flatMap fun sd =>
        let whole := new.contains sd.name
        (if whole then ((sd.init.toList ++ sd.replacedInits).flatMap (Stmt.blockCallNames ·.body)) ++
          sd.fields.flatMap (Ty.structNames ·.2) else []) ++
        (sd.methods.filter fun fd => new.contains fd.name || (whole && calledByLanguage fd.name)).flatMap
          (Stmt.blockCallNames ·.body)
    mayCall out n (new ++ seen) next

/-- Whether the run of the code that may call `names` may reach the body at
`slot`. -/
def Slot.mayRun (out : Program) (names : List Name) : Slot → Bool
  | .func i => out.funs[i]?.any (names.contains ·.name)
  | .init s | .deinit s | .replaced s _ => out.structs[s]?.any (names.contains ·.name)
  | .method s i => out.structs[s]?.any fun sd => sd.methods[i]?.any fun fd =>
      names.contains fd.name || (names.contains sd.name && calledByLanguage fd.name)

/-- Reads the bodies that a run of the expression `e` may reach. One that is
still being read cannot run. -/
def drainFor (r : Reader) (e : Expr) : Nat → M Unit
  | 0 => outside "a program that never stops growing"
  | n + 1 => do
    let st ← get
    -- A conversion calls an initializer that no text names.
    let converted := (st.out.structs.filter fun (sd : StructDecl) => !sd.implicitInits.isEmpty).map (·.name)
    -- Nor does a case of an `enum`, which stands as a place, `E.a`, or as `.a`.
    let cases := st.out.cases.flatMap fun t => t.name :: t.cases.map (·.1)
    let names := mayCall st.out 1000 [] (Expr.callNames e ++ converted ++ cases)
    if st.reading.any (·.mayRun st.out names) then
      outside "a constant that needs the function that it stands in"
    let (now, later) := st.pending.partition (·.slot.mayRun st.out names)
    if now.isEmpty then return
    set { st with pending := later }
    now.forM (readTask r)
    drainFor r e n

end MojoGrimoire.Comptime
