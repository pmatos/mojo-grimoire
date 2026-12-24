import MojoGrimoire.Comptime.DefaultValues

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
a stub for its body. It is the declaration `site` of the program. -/
def stub (r : Reader) (names : List (Name × Meaning)) (fd : FunDecl) (site : Site := .fields "") : M FunDecl := do
  let sc : Scope := { names, within := { fd with body := [] }, static := true }
  let params ← fd.params.mapM fun p => do pure { p with ty := ← noting site p.name (r.ty sc p.ty) }
  pure { fd with params, result := ← noting site "" (r.ty sc fd.result), body := stubBody }

/-- The signature of the function `fd`, called `key` (`stub`), with a parameter
for each variable that the closures among its arguments refer to. It is an
instance of the declaration `written`. -/
def signature (r : Reader) (names : List (Name × Meaning)) (key : Name) (fd : FunDecl) (written : Name := key) :
    M FunDecl := do
  withHidden key written (← stub r names fd)

/-- The names in scope at the top of the body of `fd`: its arguments, then
`names`. The receiver of a closure has no name there, since `self` is that of
the method around it. -/
def bodyNames (fd : FunDecl) (names : List (Name × Meaning)) : List (Name × Meaning) :=
  let closure := fd.name.startsWith "__call__" && (names.lookup "self").isSome
  (fd.params.filter fun p => !(closure && p.name == "self")).map (fun p => (p.name, .dynamic)) ++ names

/-- The function of index `i` of the program with the parameters `params`, by
its name there. -/
def requestFun (r : Reader) (i : Nat) (params : List (Name × Meaning)) : M Name := do
  let st ← get
  let some fd := st.source.funs[i]? | outside "a function that is not there"
  let key ← instanceKey s!"{fd.name}#{i}" params
  if let some x := st.instances.lookup key then return x
  let x ← instanceIdent fd.name params
  modify fun st => { st with instances := (key, x) :: st.instances }
  let env ← envOf fd.name
  let earlier := (st.source.funs.take i).countP (·.name == fd.name)
  let written := (signature? st.source (signatureKey none fd.name earlier)).getD {}
  let names := params ++ calledNames written params ++ env.names
  let sig ← signature r names x { fd with name := x }
  let slot := (← get).out.funs.length
  modify fun st => { st with out := { st.out with funs := st.out.funs ++ [sig] } }
  let nth (fds : List FunDecl) (y : Name) := fds.countP (·.name == y)
  addTask { slot := .func slot, source := fd, names := bodyNames fd names, refs := env.refs }
  copyDefaults r (overloadName fd.name (nth (st.source.funs.take i) fd.name))
    (overloadName x (nth ((← get).out.funs.take slot) x)) fd.params names
  pure x

/-- The functions of the program named `x` that have no parameters in
brackets, all of them, since a call chooses among them, that of texts
(`textForm`) too. -/
def requestPlain (r : Reader) (x : Name) : M Unit := do
  let p := (← get).source
  for (fd, i) in p.funs.zipIdx do
    if fd.name == x || fd.name == textForm x then
      let earlier := (p.funs.take i).countP (·.name == fd.name)
      if (signature? p (signatureKey none fd.name earlier)).isNone then
        let _ ← requestFun r i []

/-- How the program calls the values whose types the struct `x` was given in
brackets (`calledNames`). -/
def calledIn (x : Name) : M (List (Name × Meaning)) := do
  let st ← get
  pure (match st.structs.lookup x with
    | some (s, params) => calledNames ((signature? st.source s).getD {}) params
    | none => [])

/-- Puts the declaration `sd` in the place of the struct of index `i` of the
program. -/
def setStruct (i : Nat) (sd : StructDecl) : M Unit :=
  modify fun st => { st with out := { st.out with structs := st.out.structs.set i sd } }

/-- Puts the method of index `k` of the struct that the struct `x` of the program
is into `x`, and gives the task of its body. -/
def installMethod (r : Reader) (x : Name) (k : Nat) : M (Option Task) := do
  let some (s, _) := (← get).structs.lookup x | return none
  let some sd ← sourceStruct? s | return none
  let some fd := sd.methods[k]? | return none
  let fd := { fd with params := fd.params.map fun p => if p.ty == .struct s then { p with ty := .struct x } else p }
  let env ← envOf s
  let names := (← calledIn x) ++ env.names ++ [("Self", Meaning.type (.struct x))]
  let sig ← signature r names (x ++ "." ++ fd.name) fd
  let i := (← get).out.structs.findIdx (·.name == x)
  let some out := (← get).out.structs[i]? | return none
  setStruct i { out with methods := out.methods ++ [sig] }
  pure (some { slot := .method i out.methods.length, source := fd, names := bodyNames fd names, refs := env.refs })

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

/-- The most structs that one struct with parameters may become. A struct whose
operators name it with ever larger arguments has no end of them. -/
def mostInstances : Nat := 400

/-- The struct `s` of the program with the parameters `params`, by its name
there. Its other methods stand there once something calls them
(`callMethod`), but for those that a trait promises or that the language calls,
the cases of an `enum` or a `union` (#1810), and those with parameters of their
own (`requestMethod`). -/
def requestStruct (r : Reader) (s : Name) (params : List (Name × Meaning)) : M Name := do
  let key ← instanceKey s params
  if let some x := (← get).instances.lookup key then return x
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  if ((← get).structs.countP (·.2.1 == s)) ≥ mostInstances then outside "a struct with ever larger arguments"
  let x ← instanceIdent s params
  let i := (← get).out.structs.length
  let source := (← get).source
  unless params.isEmpty do
    let name := (printedName (← get).out s params).getD ""
    modify fun st => { st with out := { st.out with shown := (x, name) :: st.out.shown } }
  modify fun st => { st with
    instances := (key, x) :: st.instances, structs := (x, s, params) :: st.structs
    out := { st.out with structs := st.out.structs ++
      [{ sd with name := x, fields := [], methods := [], init := none, deinit := none, replacedInits := [] }] } }
  let names := (← calledIn x) ++ (← envOf s).names ++ [("Self", Meaning.type (.struct x))]
  let plain (m : Name) (earlier : Nat) := (signature? source (signatureKey (some s) m earlier)).isNone
  let self (fd : FunDecl) : FunDecl :=
    { fd with params := fd.params.map fun p => if p.ty == .struct s then { p with ty := .struct x } else p }
  let sc : Scope := { names, within := declScope x, static := true }
  let fields ← sd.fields.mapM fun (f, t) => do pure (f, ← r.ty sc t)
  let done : StructDecl := { sd with
    name := x, fields, methods := [], init := none, deinit := sd.deinit.map fun _ => stubBody, replacedInits := [] }
  setStruct i done
  let init ← sd.init.mapM (signature r names (x ++ ".__init__") ∘ self)
  let replacedInits ← (sd.replacedInits.map self).mapM (stub r names)
  setStruct i { done with init, replacedInits }
  let promised := (conformedTraits source sd).flatMap fun tr => tr.methods.map (·.name)
  let methods := sd.methods.zipIdx.filter fun (fd, k) => plain fd.name ((sd.methods.take k).countP (·.name == fd.name))
  let cases := (source.cases.filter (·.name == s)).flatMap fun t => t.cases.map (·.1)
  let (now, later) := methods.partition fun (fd, _) =>
    calledByLanguage fd.name || promised.contains fd.name || cases.contains fd.name
  modify fun st => { st with uncalled := later.map (fun (fd, k) => (x, fd.name, k)) ++ st.uncalled }
  let tasks ← now.mapM fun (_, k) => installMethod r x k
  for t in tasks.reverse do
    if let some t := t then addTask t
  if let some body := sd.deinit then
    let fd := deinitDecl x body
    addTask ⟨.deinit i, fd, bodyNames fd names, [], []⟩
  for (fd, k) in (sd.replacedInits.map self).zipIdx.reverse do
    if fd.name == "__init__" then addTask ⟨.replaced i k, fd, bodyNames fd names, [], []⟩
  if let some fd := sd.init.map self then addTask ⟨.init i, fd, bodyNames fd names, [], []⟩
  for key in declaredKeys source do
    if key == s || key.startsWith (s ++ ".") then
      copyDefaults r key (x ++ (key.drop s.length).toString) (defaultParams source key).1 names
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
  let env ← envOf s
  let earlier := (sd.methods.take k).countP (·.name == fd.name)
  let written := (signature? (← get).source (signatureKey (some s) fd.name earlier)).getD {}
  let names := params ++ calledNames written params ++ (← calledIn x) ++ env.names ++ [("Self", Meaning.type (.struct x))]
  let fd := { fd with params := fd.params.map fun p => if p.ty == .struct s then { p with ty := .struct x } else p }
  let sig ← signature r names (x ++ "." ++ m) { fd with name := m } (x ++ "." ++ fd.name)
  let i := (← get).out.structs.findIdx (·.name == x)
  let some out := (← get).out.structs[i]? | outside "a struct that is not there"
  setStruct i { out with
    methods := out.methods ++ [sig]
    statics := if sd.statics.contains fd.name then out.statics ++ [m] else out.statics }
  addTask { slot := .method i out.methods.length, source := fd, names := bodyNames fd names, refs := env.refs }
  copyDefaults r (s ++ "." ++ overloadName fd.name earlier) (x ++ "." ++ m) fd.params names
  pure m

/-- Reads the body of the task `t`, in its place. -/
def readTask (r : Reader) (t : Task) : M Unit := do
  let st ← get
  let (places, current) := (st.places, st.current)
  let within := match t.slot with
    | .func i => st.out.funs[i]?
    | .init s => st.out.structs[s]?.bind (·.init)
    | .deinit s => st.out.structs[s]?.map fun (sd : StructDecl) => deinitDecl sd.name []
    | .method s i => st.out.structs[s]?.bind (·.methods[i]?)
    | .replaced s i => st.out.structs[s]?.bind (·.replacedInits[i]?)
  let some within := within | outside "a body with no place"
  let owner := ((t.slot.owner st.out).bind fun x => st.structs.lookup x).elim "" (·.1)
  let types := ", ".intercalate ((t.source.params.filter (·.name != "self")).map (Print.tyText ·.ty))
  let refs := t.refs ++ hiddenRefs ((st.passes.lookup (t.slot.place st.out)).getD [])
  set { st with
    reading := t.slot :: st.reading, places := [], refs, kept := [],
    current := s!"{owner}.{t.source.name}({types})" }
  let body ← r.block { names := t.names, within := { within with body := [] }, facts := t.facts, around := t.names.length } t.source.body
  modify fun st' => { st' with
    out := setBody st'.out t.slot body, reading := st'.reading.erase t.slot, places, refs := st.refs, kept := st.kept, current }

/-- Reads the bodies that wait, the next one first. -/
def drain (r : Reader) : Nat → M Unit
  | 0 => outside "a program that never stops growing"
  | n + 1 => do
    let st ← get
    let t :: rest := st.pending | return
    set { st with pending := rest }
    readTask r t
    drain r n

/-- Whether the method `m` writes a value as a text. -/
def writesValue (m : Name) : Bool := m == "write_to" || m == "write_repr_to"

/-- The names that the run of the code that names `names` may call, by the
bodies of the program `out`: a struct stands for its initializers, its
destructor and the methods that the language calls, those that write a value
only if `writes` holds. -/
def mayCall (out : Program) (writes : Bool) : Nat → List Name → List Name → List Name
  | 0, seen, _ => seen
  | n + 1, seen, names =>
    let new := (names.filter (!seen.contains ·)).eraseDups
    if new.isEmpty then seen else
    let next := (out.funs.filter (new.contains ·.name)).flatMap (Stmt.blockCallNames ·.body) ++
      out.structs.flatMap fun sd =>
        let whole := new.contains sd.name
        (if whole then ((sd.init.toList ++ sd.replacedInits).flatMap (Stmt.blockCallNames ·.body)) ++
          sd.fields.flatMap (Ty.structNames ·.2) else []) ++
        (sd.methods.filter fun fd => new.contains fd.name || (whole && calledByLanguage fd.name && (writes || !writesValue fd.name))).flatMap
          (Stmt.blockCallNames ·.body)
    mayCall out writes n (new ++ seen) next

/-- The names that the run of the code that names `names` may call, and whether it
may write a value as a text: only what the program does not declare does, but
for the types of numbers. So a constant of a struct may stand in the `write_to`
of that struct. -/
def reachable (out : Program) (names : List Name) : List Name × Bool :=
  let silent (x : Name) := (NumTy.ofName? x).isSome || x == "Int" || x == "Bool" || out.funs.any (·.name == x) ||
    out.structs.any fun sd => sd.name == x || sd.methods.any (·.name == x)
  let seen := mayCall out false 1000 [] names
  if seen.all silent then (seen, false) else (mayCall out true 1000 [] names, true)

/-- Whether the run of the code that may call `names`, and may write values if
`writes` holds, may reach the body at `slot`. -/
def Slot.mayRun (out : Program) (names : List Name) (writes : Bool) : Slot → Bool
  | .func i => out.funs[i]?.any (names.contains ·.name)
  | .init s | .deinit s | .replaced s _ => out.structs[s]?.any (names.contains ·.name)
  | .method s i => out.structs[s]?.any fun sd => sd.methods[i]?.any fun fd =>
      names.contains fd.name || (names.contains sd.name && calledByLanguage fd.name && (writes || !writesValue fd.name))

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
    let (names, writes) := reachable st.out (Expr.callNames e ++ converted ++ cases)
    if st.reading.any (·.mayRun st.out names writes) then
      outside "a constant that needs the function that it stands in"
    let (now, later) := st.pending.partition (·.slot.mayRun st.out names writes)
    if now.isEmpty then return
    set { st with pending := later }
    now.forM (readTask r)
    drainFor r e n

end MojoGrimoire.Comptime
