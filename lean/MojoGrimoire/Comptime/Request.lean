import MojoGrimoire.Comptime.AddedInits
import MojoGrimoire.Comptime.PrintedName
import MojoGrimoire.Parse.DefaultValues

/-!
The structs and functions of the program that a run needs.

One with parameters in brackets is one ordinary declaration for each set of
their values, under a name of its own. Its signature stands in the program
from its first use on, and its body is read after the one that uses it: the
last call first, as the compiler reports the errors of what a function calls.
A method stands there from its first call on, and those whose names begin with
`__`, which operations of the language call, from the start.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The name in the program of the declaration `x` with the parameters
`params`: `x` itself when it has none. -/
def instanceIdent (x : Name) (params : List (Name × Meaning)) : M Name := do
  if params.isEmpty then return x
  let st ← get
  let taken (y : Name) := st.source.structs.any (·.name == y) || st.source.funs.any (·.name == y)
  let y := s!"{x.replace "." "_"}__v{st.instances.length}"
  pure (if taken y then y ++ "_" else y)

/-- The key of the declaration `x` with the parameters `params`. -/
def instanceKey (x : Name) (params : List (Name × Meaning)) : M String := do
  let st ← get
  pure (x ++ "[" ++ ", ".intercalate (params.map fun (_, m) => meaningText st.table m) ++ "]")

/-- Whether the language calls the method `m` without its name in the
program. -/
def calledByLanguage (m : Name) : Bool :=
  m.startsWith "__" || m == "write_to" || m == "write_repr_to" || m.startsWith "$"

/-- Adds the task of a body. The pass that checks every declaration reads each
body once, for no call. A function that runs instructions of the machine has
none to read. -/
def addTask (t : Task) : M Unit := do
  let st ← get
  let f := t.source.name
  if !st.checking && machineFunctions.contains f && st.source.imported.contains f then
    outside s!"a call of `{f}` that is reached"
  modify fun st => if st.checking then st else { st with pending := t :: st.pending }

/-- The signature of the function `fd` in the scope of the names `names`, with
a stub for its body. -/
def stub (r : Reader) (names : List (Name × Meaning)) (fd : FunDecl) : M FunDecl := do
  let sc : Scope := { names, within := { fd with body := [] }, static := true }
  let params ← fd.params.mapM fun p => do pure { p with ty := ← r.ty sc p.ty }
  let raises ← match fd.raises with
    | .error t => do pure (.error (← r.ty sc t))
    | raises => pure raises
  pure { fd with params, result := ← r.ty sc fd.result, raises, body := stubBody }

/-- The names in scope at the top of the body of `fd`: its arguments, then
`names`. -/
def bodyNames (fd : FunDecl) (names : List (Name × Meaning)) : List (Name × Meaning) :=
  fd.params.map (fun p => (p.name, .dynamic)) ++ names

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

/-- The function of index `i` of the program with the parameters `params`, by
its name there. -/
def requestFun (r : Reader) (i : Nat) (params : List (Name × Meaning)) : M Name := do
  let st ← get
  let some fd := st.source.funs[i]? | outside "a function that is not there"
  let key ← instanceKey s!"{fd.name}#{i}" params
  if let some x := st.instances.lookup key then return x
  let x ← instanceIdent fd.name params
  modify fun st => { st with instances := (key, x) :: st.instances }
  let sig ← stub r params { fd with name := x }
  let slot := (← get).out.funs.length
  modify fun st => { st with out := { st.out with funs := st.out.funs ++ [sig] } }
  let nth (fds : List FunDecl) (y : Name) := fds.countP (·.name == y)
  addTask ⟨.func slot, fd, bodyNames fd params, []⟩
  copyDefaults r (overloadName fd.name (nth (st.source.funs.take i) fd.name))
    (overloadName x (nth ((← get).out.funs.take slot) x)) fd.params params
  pure x

/-- The functions of the program named `x` that have no parameters in
brackets, all of them, since a call chooses among them. -/
def requestPlain (r : Reader) (x : Name) : M Unit := do
  let p := (← get).source
  for (fd, i) in p.funs.zipIdx do
    if fd.name == x then
      let earlier := (p.funs.take i).countP (·.name == x)
      if (signature? p (signatureKey none x earlier)).isNone then
        let _ ← requestFun r i []

/-- The declaration `fd` of the struct `s` with the type `Self` for each
parameter of the type `s`, such as the receiver. -/
def withSelf (s : Name) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p => if p.ty == .struct s then { p with ty := .struct "Self" } else p }

/-- Puts the method of index `k` of the struct that the struct `x` of the program
is into `x`, and gives the task of its body. -/
def installMethod (r : Reader) (x : Name) (k : Nat) : M (Option Task) := do
  let some (s, _) := (← get).structs.lookup x | return none
  let some sd ← sourceStruct? s | return none
  let some fd := sd.methods[k]? | return none
  let fd := withSelf s fd
  let names := [("Self", Meaning.type (.struct x))]
  let sig ← stub r names fd
  let i := (← get).out.structs.findIdx (·.name == x)
  let some out := (← get).out.structs[i]? | return none
  setStruct i { out with methods := out.methods ++ [sig] }
  pure (some ⟨.method i out.methods.length, fd, bodyNames fd names, []⟩)

/-- Records that the program calls the method `m` of the struct `x`, or of any
struct when it is not known: its signature and its body are read. -/
def callMethod (r : Reader) (x : Option Name) (m : Name) : M Unit := do
  let st ← get
  let called (y : Name) (n : Name) : Bool := n == m && x.all (· == y)
  let (now, later) := st.uncalled.partition fun (y, n, _) => called y n
  if now.isEmpty then return
  set { st with uncalled := later }
  let tasks ← now.mapM fun (y, _, k) => installMethod r y k
  for t in tasks.reverse do
    if let some t := t then addTask t

/-- The struct `s` of the program with the parameters `params`, by its name
there. Its other methods stand there once something calls them
(`callMethod`), but for those that a trait promises or that the language calls,
and those with parameters of their own (`requestMethod`, `requestInit`). -/
def requestStruct (r : Reader) (s : Name) (params : List (Name × Meaning)) : M Name := do
  let key ← instanceKey s params
  if let some x := (← get).instances.lookup key then return x
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  let x ← instanceIdent s params
  let i := (← get).out.structs.length
  let source := (← get).source
  unless params.isEmpty do
    let name := (printedName (← get).out s params).getD ""
    modify fun st => { st with out := { st.out with shown := (x, name) :: st.out.shown } }
  let (sd, inits) := withPlainInits source sd
  modify fun st => { st with
    instances := (key, x) :: st.instances, structs := (x, s, params) :: st.structs
    out := { st.out with structs := st.out.structs ++
      [{ sd with name := x, fields := [], methods := [], init := none, deinit := none, replacedInits := [] }] } }
  let names := [("Self", Meaning.type (.struct x))]
  let signature (m : Name) (earlier : Nat) := signature? source (signatureKey (some s) m earlier)
  let sc : Scope := { names, within := declScope x, static := true }
  let fields ← sd.fields.mapM fun (f, t) => do pure (f, ← r.ty sc t)
  let done : StructDecl := { sd with
    name := x, fields, methods := [], init := none, deinit := sd.deinit.map fun _ => stubBody, replacedInits := [] }
  setStruct i done
  let init ← sd.init.mapM (stub r names ∘ withSelf s)
  let replacedInits ← (sd.replacedInits.map (withSelf s)).mapM (stub r names)
  setStruct i { done with init, replacedInits }
  let promised := (conformedTraits source sd).flatMap fun tr => tr.methods.map (·.name)
  let several (m : Name) := sd.methods.countP (·.name == m) > 1
  let signatureAt (fd : FunDecl) (k : Nat) := signature fd.name ((sd.methods.take k).countP (·.name == fd.name))
  let (methods, opened) := sd.methods.zipIdx.partition fun (fd, k) => (signatureAt fd k).isNone
  -- An operator or a `with` calls the one that fits best, which only a call by name finds.
  if let some (fd, _) := opened.find? fun (fd, k) => calledByLanguage fd.name && several fd.name &&
      !(signatureAt fd k).any (neverExit source s fd.name (methods.map (·.1))) then
    outside s!"one of several `{fd.name}` with parameters in brackets"
  let (now, later) := methods.partition fun (fd, _) => calledByLanguage fd.name || promised.contains fd.name
  modify fun st => { st with uncalled := later.map (fun (fd, k) => (x, fd.name, k)) ++ st.uncalled }
  let tasks ← now.mapM fun (_, k) => installMethod r x k
  for t in tasks.reverse do
    if let some t := t then addTask t
  if let some body := sd.deinit then
    let fd := deinitDecl x body
    addTask ⟨.deinit i, fd, bodyNames fd names, []⟩
  for (fd, k) in (sd.replacedInits.map (withSelf s)).zipIdx.reverse do
    if fd.name == "__init__" then addTask ⟨.replaced i k, fd, bodyNames fd names, []⟩
  if let some fd := sd.init.map (withSelf s) then addTask ⟨.init i, fd, bodyNames fd names, []⟩
  for key in declaredKeys source do
    if key.startsWith (s ++ ".") then
      let own := x ++ (key.drop s.length).toString
      let own := if baseName key != s ++ ".__init__" then some own else
        (inits.idxOf? ((overloadIndex key).getD 0)).map (overloadName (x ++ ".__init__"))
      if let some own := own then copyDefaults r key own (defaultParams source key).1 names
  pure x

/-- The method of index `k` of the struct that the struct `x` of the program
is, which has the parameters `params` of its own, by its name there. -/
def requestMethod (r : Reader) (x : Name) (k : Nat) (params : List (Name × Meaning)) : M Name := do
  let some (s, _) := (← get).structs.lookup x | outside "a struct that is not there"
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  let some fd := sd.methods[k]? | outside "a method that is not there"
  let key ← instanceKey s!"{x}.{fd.name}#{k}" params
  if let some m := (← get).instances.lookup key then return m
  let m ← instanceIdent fd.name params
  modify fun st => { st with instances := (key, m) :: st.instances }
  let names := params ++ [("Self", Meaning.type (.struct x))]
  let fd := withSelf s fd
  let sig ← stub r names { fd with name := m }
  let i := (← get).out.structs.findIdx (·.name == x)
  let some out := (← get).out.structs[i]? | outside "a struct that is not there"
  setStruct i { out with
    methods := out.methods ++ [sig]
    statics := if sd.statics.contains fd.name then out.statics ++ [m] else out.statics }
  addTask ⟨.method i out.methods.length, fd, bodyNames fd names, []⟩
  copyDefaults r (s ++ "." ++ overloadName fd.name ((sd.methods.take k).countP (·.name == fd.name)))
    (x ++ "." ++ m) fd.params names
  pure m

/-- The initializer at the place `k` of the struct that the struct `x` of the
program is, with the parameters `params` of its own, by the parameter that tells
it from the others (`taggedInit`). -/
def requestInit (r : Reader) (x : Name) (k : Nat) (params : List (Name × Meaning)) : M Name := do
  let some (s, _) := (← get).structs.lookup x | outside "a struct that is not there"
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  let some fd := (writtenInits sd)[k]? | outside "an initializer that is not there"
  let key ← instanceKey s!"{x}.__init__#{k}" params
  if let some tag := (← get).instances.lookup key then return tag
  let tag := instanceTag (← get).instances.length
  modify fun st => { st with instances := (key, tag) :: st.instances }
  let names := params ++ [("Self", Meaning.type (.struct x))]
  let fd := withSelf s fd
  let slot ← addInit x (← stub r names (taggedInit tag fd))
  addTask ⟨slot, fd, bodyNames fd names, []⟩
  let own := overloadName (s ++ ".__init__") k
  modify fun st =>
    let m := taggedMarkers fd ((st.source.markers.lookup own).getD {})
    { st with out := { st.out with markers := st.out.markers ++ [(taggedKey x tag st.out, m)] } }
  copyDefaults r own "" fd.params names (place := taggedKey x tag)
  pure tag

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

/-- Whether the function `f` of the file is among `names`, called or as a
value. -/
def namesFunction (names : List Name) (f : Name) : Bool := names.contains f || names.contains (namedValue f)

/-- The names that the run of the code that names `names` may call, by the
bodies of the program `out`: a struct stands for its initializers, its
destructor and the methods that the language calls, and a function named as a
value may be called. -/
def mayCall (out : Program) : Nat → List Name → List Name → List Name
  | 0, seen, _ => seen
  | n + 1, seen, names =>
    let new := (names.filter (!seen.contains ·)).eraseDups
    if new.isEmpty then seen else
    let next := (out.funs.filter (namesFunction new ·.name)).flatMap (Stmt.blockCallNames ·.body) ++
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
still being read cannot run, but its function may be named as a value. -/
def drainFor (r : Reader) (e : Expr) : Nat → M Unit
  | 0 => outside "a program that never stops growing"
  | n + 1 => do
    let st ← get
    -- A conversion calls an initializer that no text names.
    let converted := (st.out.structs.filter fun (sd : StructDecl) => !sd.implicitInits.isEmpty).map (·.name)
    let names := mayCall st.out 1000 [] (Expr.callNames e ++ converted)
    if st.reading.any (·.mayRun st.out names) then
      outside "a constant that needs the function that it stands in"
    let valued := (st.out.funs.map (·.name)).filter (names.contains <| namedValue ·)
    let (now, later) := st.pending.partition (·.slot.mayRun st.out (valued ++ names))
    if now.isEmpty then return
    set { st with pending := later }
    now.forM (readTask r)
    drainFor r e n

end MojoGrimoire.Comptime
