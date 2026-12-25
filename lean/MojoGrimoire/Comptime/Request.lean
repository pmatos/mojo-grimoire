import MojoGrimoire.Comptime.DefaultValues
import MojoGrimoire.Comptime.Conditions
import MojoGrimoire.Comptime.Instructions
import MojoGrimoire.Comptime.RepeatedNames
import MojoGrimoire.Comptime.SystemCall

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

/-- Adds the task of a body. The pass that checks every declaration reads each
body once, for no call. A function that asks about the processor or runs an
instruction of it gets its body here (`processorBody`, and `systemCallBody?` for
a call of the system), if the model has one. -/
def addTask (t : Task) : M Unit := do
  let st ← get
  if st.checking then return
  let f := t.source.name
  let t ← if !((machineFunctions ++ layoutQuestions).contains f && st.source.imported.contains f) then pure t else
    match processorBody st t.source t.names <|> systemCallBody? t.source t.names with
    | some body => pure { t with source := { t.source with body } }
    | none => outside s!"a call of `{f}` that is reached"
  modify fun st => { st with pending := t :: st.pending }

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
  (fd.params.filter fun p => !(closure && p.name == "self")).map (fun p => (bareName p.name, .dynamic)) ++ names

/-- The function of index `i` of the program with the parameters `params`, by
its name there. The type `type_of(e)` of an expression that has no type yet is no
parameter that a body can be read with. -/
def requestFun (r : Reader) (i : Nat) (params : List (Name × Meaning)) : M Name := do
  let st ← get
  if params.any fun p => if let .type (.struct s) := p.2 then s.startsWith "type_of(" else false then
    outside "`type_of` in a type with arguments"
  let some fd := st.source.funs[i]? | outside "a function that is not there"
  -- No argument of a function that takes only numbers and texts tells an origin.
  let params := if fd.params.all (·.ty matches .num _ | .bool | .string) then params else closedParams "" params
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

/-- The declaration `fd` of the struct `s` with the type `self` for each
parameter of the type `s`, such as the receiver. -/
def withSelf (s : Name) (fd : FunDecl) (self : Name := "Self") : FunDecl :=
  { fd with params := fd.params.map fun p => if p.ty == .struct s then { p with ty := .struct self } else p }

/-- The name of the type of the receiver where the names `env` surround the
struct `x`: `Self`, but in a closure that is the struct around it. -/
def selfName (env : Env) (x : Name) : Name := if (env.names.lookup "Self").isSome then x else "Self"

/-- How the program calls the values whose types the struct `x` was given in
brackets (`calledNames`). -/
def calledIn (x : Name) : M (List (Name × Meaning)) := do
  let st ← get
  pure (match st.structs.lookup x with
    | some (s, params) => calledNames ((signature? st.source s).getD {}) params
    | none => [])

/-- Puts the method of index `k` of the struct that the struct `x` of the program
is into `x`, and gives the task of its body. -/
def installMethod (r : Reader) (x : Name) (k : Nat) : M (Option Task) := do
  let some (s, _) := (← get).structs.lookup x | return none
  let some sd ← instanceDecl? x s | return none
  let some fd := sd.methods[k]? | return none
  let own := ((← get).keptMethods.lookup (x, k)).getD fd.name
  let env ← envOf s
  let fd := withSelf s fd (selfName env x)
  let names := (← calledIn x) ++ env.names ++ [("Self", Meaning.type ((← get).ownStruct x))]
  let sig ← signature r names (x ++ "." ++ own) { fd with name := own } (x ++ "." ++ fd.name)
  let i := (← get).out.structs.findIdx (·.name == x)
  let some out := (← get).out.structs[i]? | return none
  setStruct i { out with
    methods := out.methods ++ [sig]
    statics := if sd.staticAt k then out.statics ++ [out.nextName fd.name] else out.statics }
  pure (some { slot := .method i out.methods.length, source := fd, names := bodyNames fd names, refs := env.refs })

/-- Records that the program calls the method `m` of the struct `x`, or of any
struct when it is not known: its signature and its body are read. -/
def callMethod (r : Reader) (x : Option Name) (m : Name) : M Unit := do
  let st ← get
  let called (y : Name) (n : Name) : Bool := n == m && x.all (heldStruct · == y)
  let (now, later) := st.uncalled.partition fun (y, n, _) => called y n
  if now.isEmpty then return
  set { st with uncalled := later }
  let tasks ← now.mapM fun (y, _, k) => installMethod r y k
  for t in tasks.reverse do
    if let some t := t then addTask t

/-- Reads the signatures of the methods of type parameters that operations of the
language call, such as `x[i]`. The type of one may be a member of the type
parameter with such methods in turn: those are read when an expression comes to
them, up to a depth. -/
def readOperations (r : Reader) : M Unit := do
  let st ← get
  unless st.checking do return
  for (x, m, _) in st.uncalled do
    if calledByLanguage m && isArchetype st.out x && (x.splitOn "__").length < 8 then callMethod r (some x) m

/-- The most structs that one struct with parameters may become. A struct whose
operators name it with ever larger arguments has no end of them. -/
def mostInstances : Nat := 400

/-- The struct `s` of the program with the parameters `params`, by its name
there. Its other methods stand there once something calls them
(`callMethod`), but for those that a trait promises or that the language calls,
the cases of an `enum` or a `union` (#1810), and those with parameters of their
own (`requestMethod`, `requestInit`). -/
def requestStruct (r : Reader) (s : Name) (params : List (Name × Meaning)) : M Name := do
  let brought := paramOrigins params
  -- What the struct's own origin parameters are, its arguments tell.
  let own := refOrigins (← get).source s
  let origins := if brought.isEmpty then [] else
    (own.map fun _ => (.inferred, .open)) ++ brought
  let params := closedParams "Self." params
  let key ← instanceKey s params
  if let some x := (← get).instances.lookup key then return heldName x origins
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  if ((← get).structs.countP (·.2.1 == s)) ≥ mostInstances then outside "a struct with ever larger arguments"
  let x ← instanceIdent s params
  let i := (← get).out.structs.length
  let source := (← get).source
  unless params.isEmpty do
    let name := (printedName (← get).out s params).getD ""
    modify fun st => { st with out := { st.out with shown := (x, name) :: st.out.shown } }
  let written := sd
  let (sd, inits) := withPlainInits source sd
  modify fun st => { st with
    instances := (key, x) :: st.instances, structs := (x, s, params) :: st.structs
    out := { st.out with structs := st.out.structs ++
      [{ sd with name := x, fields := [], methods := [], init := none, deinit := none, replacedInits := [], statics := [] }] } }
  if x != s then
    let kinds := (source.cases.filter (·.name == s)).map ({ · with name := x, origin := s })
    modify fun st => { st with out := { st.out with cases := st.out.cases ++ kinds } }
  unless origins.isEmpty do
    let m := (source.markers.lookup s).getD {}
    let refs := (paramOrigins params).flatMap fun (_, o) => o.places.filterMap fun p =>
      (originName? p.root).map fun o => (o, [p])
    modify fun st => { st with out := { st.out with markers := st.out.markers ++ [(x, { m with refs := m.refs ++ refs })] } }
  let env ← envOf s
  let names := (← calledIn x) ++ env.names ++ [("Self", Meaning.type ((← get).ownStruct x))]
  let own (fd : FunDecl) := withSelf s fd (selfName env x)
  let bracketsOf (m : Name) (earlier : Nat) := signature? source (signatureKey (some s) m earlier)
  let sc : Scope := { names, within := declScope x, static := true }
  let fields ← sd.fields.mapM fun (f, t) => do pure (f, ← storedField x sd f (← r.ty sc t))
  let fields := fields ++ (← repeatedFields sd (params.map (·.1)))
  let sd ← conditioned r x sd params
  let done : StructDecl := { sd with
    name := x, fields, methods := [], init := none, deinit := sd.deinit.map fun _ => stubBody, replacedInits := [] }
  setStruct i done
  let init ← sd.init.mapM (signature r names (x ++ ".__init__") ∘ own)
  let replacedInits ← (sd.replacedInits.map own).mapM (stub r names)
  setStruct i { done with init, replacedInits }
  tellOpenInits x written
  let promised := (conformedTraits source sd).flatMap fun tr => tr.methods.map (·.name)
  let st ← get
  let kept (k : Nat) := (st.keptMethods.lookup (x, k)).isSome
  let known (m : Name) := !st.waiting.any fun (y, n, _) => y == x && n == m
  let several (m : Name) := sd.methods.countP (·.name == m) > 1
  let signatureAt (fd : FunDecl) (k : Nat) := bracketsOf fd.name ((sd.methods.take k).countP (·.name == fd.name))
  let (methods, opened) := sd.methods.zipIdx.partition fun (fd, k) => kept k || (signatureAt fd k).isNone
  -- A `with` or a loop calls the one that fits best, which only the calls of `calledByOperator`, those by name and,
  -- for an `__exit__`, `errorExitOf` find.
  if let some (fd, _) := opened.find? fun (fd, k) => calledByLanguage fd.name && several fd.name && !calledByOperator fd.name &&
      (whereOf source sd k).isNone && !(fd.name == "__exit__" && fd.params.length > 1) then
    outside s!"one of several `{fd.name}` with parameters in brackets"
  let cases := (source.cases.filter (·.name == s)).flatMap fun t => t.cases.map (·.1)
  let (now, later) := methods.partition fun (fd, k) =>
    (calledByLanguage fd.name || promised.contains fd.name || cases.contains fd.name) && (!kept k || known fd.name)
  modify fun st => { st with uncalled := later.map (fun (fd, k) => (x, fd.name, k)) ++ st.uncalled }
  let tasks ← now.mapM fun (_, k) => installMethod r x k
  for t in tasks.reverse do
    if let some t := t then addTask t
  if let some body := sd.deinit then
    let fd := ownDeinit (← get).out x body
    addTask ⟨.deinit i, fd, bodyNames fd names, [], []⟩
  for (fd, k) in (sd.replacedInits.map own).zipIdx.reverse do
    if fd.name == "__init__" then addTask ⟨.replaced i k, fd, bodyNames fd names, [], []⟩
  if let some fd := sd.init.map own then addTask ⟨.init i, fd, bodyNames fd names, [], []⟩
  -- A method with parameters in brackets has its own with each copy (`requestMethod`).
  let ownKeys := opened.map fun (fd, k) => s ++ "." ++ overloadName fd.name ((sd.methods.take k).countP (·.name == fd.name))
  for key in declaredKeys source do
    if ((key == s && origins.isEmpty) || key.startsWith (s ++ ".")) && !ownKeys.contains key then
      let own := x ++ (key.drop s.length).toString
      let own := if baseName key != s ++ ".__init__" then some own else
        (inits.idxOf? ((overloadIndex key).getD 0)).map (overloadName (x ++ ".__init__"))
      if let some own := own then copyDefaults r key own (defaultParams source key).1 names
  pure (heldName x origins)

/-- The method of index `k` of the struct that the struct `x` of the program
is, which has the parameters `params` of its own, by its name there. -/
def requestMethod (r : Reader) (x : Name) (k : Nat) (params : List (Name × Meaning)) : M Name := do
  let some (s, _) := (← get).structs.lookup x | outside "a struct that is not there"
  if let some m := (← get).keptMethods.lookup (x, k) then return m
  let some sd ← instanceDecl? x s | outside "a struct that is not there"
  let some fd := sd.methods[k]? | outside "a method that is not there"
  let params := closedParams "" params
  let key ← instanceKey s!"{x}.{fd.name}#{k}" params
  if let some m := (← get).instances.lookup key then return m
  let m ← instanceIdent fd.name params
  modify fun st => { st with instances := (key, m) :: st.instances }
  let env ← envOf s
  let earlier := (sd.methods.take k).countP (·.name == fd.name)
  let written := (signature? (← get).source (signatureKey (some s) fd.name earlier)).getD {}
  let names := params ++ calledNames written params ++ (← calledIn x) ++ env.names ++ [("Self", Meaning.type ((← get).ownStruct x))]
  let fd := withSelf s fd (selfName env x)
  let sig ← signature r names (x ++ "." ++ m) { fd with name := m } (x ++ "." ++ fd.name)
  let i := (← get).out.structs.findIdx (·.name == x)
  let some out := (← get).out.structs[i]? | outside "a struct that is not there"
  setStruct i { out with
    methods := out.methods ++ [sig]
    statics := if sd.staticAt k then out.statics ++ [out.nextName m] else out.statics }
  addTask { slot := .method i out.methods.length, source := fd, names := bodyNames fd names, refs := env.refs }
  copyDefaults r (s ++ "." ++ overloadName fd.name earlier) (x ++ "." ++ m) fd.params names
  pure m

/-- The initializer at the place `k` of the struct that the struct `x` of the
program is, with the parameters `params` of its own, by the parameter that tells
it from the others (`taggedInit`). -/
def requestInit (r : Reader) (x : Name) (k : Nat) (params : List (Name × Meaning)) : M Name := do
  let some (s, _) := (← get).structs.lookup x | outside "a struct that is not there"
  let some sd ← sourceStruct? s | outside "a struct that is not there"
  let some fd := (writtenInits sd)[k]? | outside "an initializer that is not there"
  let params := closedParams "" params
  let key ← instanceKey s!"{x}.__init__#{k}" params
  if let some tag := (← get).instances.lookup key then return tag
  let tag := instanceTag (← get).instances.length
  modify fun st => { st with instances := (key, tag) :: st.instances }
  let env ← envOf s
  let written := (signature? (← get).source (signatureKey (some s) "__init__" k)).getD {}
  let names := params ++ calledNames written params ++ (← calledIn x) ++ env.names ++ [("Self", Meaning.type ((← get).ownStruct x))]
  let fd := withSelf s fd (selfName env x)
  let slot ← addInit x (← signature r names (x ++ "." ++ tag) (taggedInit tag fd))
  addTask { slot, source := fd, names := bodyNames fd names, refs := env.refs }
  let own := overloadName (s ++ ".__init__") k
  let written := ((← get).source.markers.lookup own).getD {}
  let m := taggedMarkers { fd with params := (← stub r names fd).params } (← withSlotMarkers r { names, within := declScope own } fd.params written)
  modify fun st =>
    { st with out := { st.out with markers := st.out.markers ++ [(taggedKey x tag st.out, m)] } }
  copyDefaults r own "" fd.params names (place := taggedKey x tag)
  pure tag

/-- Reads the body of the task `t`, in its place. -/
def readTask (r : Reader) (t : Task) : M Unit := do
  let st ← get
  let (places, current) := (st.places, st.current)
  let within := match t.slot with
    | .func i => st.out.funs[i]?
    | .init s => st.out.structs[s]?.bind (·.init)
    | .deinit s => st.out.structs[s]?.map fun (sd : StructDecl) => ownDeinit st.out sd.name []
    | .method s i => st.out.structs[s]?.bind (·.methods[i]?)
    | .replaced s i => st.out.structs[s]?.bind (·.replacedInits[i]?)
  let some within := within | outside "a body with no place"
  let owner := ((t.slot.owner st.out).bind fun x => st.structs.lookup x).elim "" (·.1)
  let types := ", ".intercalate ((t.source.params.filter (·.name != "self")).map (Print.tyText ·.ty))
  let refs := t.refs ++ hiddenRefs ((st.passes.lookup (t.slot.place st.out)).getD [])
  set { st with
    reading := t.slot :: st.reading, places := [], refs, kept := [],
    current := s!"{owner}.{t.source.name}({types})" }
  let sc : Scope :=
    { names := t.names, within := { within with body := [] }, facts := t.facts, around := t.names.length }
  let (names, ss) ← withPackNames r sc t.source.params t.source.body
  let body ← r.block { sc with names } ss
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

/-- Reads the bodies that a run of the expression `e` may reach. One that is
still being read cannot run, but its function may be named as a value. -/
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
    if needsProcessor st names then throw (.rejected ⟨st.current, .failedEvaluation⟩)
    let valued := (st.out.funs.map (·.name)).filter (names.contains <| namedValue ·)
    let (now, later) := st.pending.partition (·.slot.mayRun st.out (valued ++ names) writes)
    if now.isEmpty then return
    set { st with pending := later }
    now.forM (readTask r)
    drainFor r e n

end MojoGrimoire.Comptime
