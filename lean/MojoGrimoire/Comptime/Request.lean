import MojoGrimoire.Comptime.PrintedName
import MojoGrimoire.Comptime.Conditions
import MojoGrimoire.Comptime.LiteralType
import MojoGrimoire.Comptime.OpenInits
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
a stub for its body. A type may ask for the type of a parameter before it
(`typeOfMeaning`). -/
def stub (r : Reader) (names : List (Name × Meaning)) (fd : FunDecl) : M FunDecl := do
  let after (params : List Param) : Scope :=
    { names := params.reverse.map (fun p => (p.name, .dynamic)) ++ names, within := { fd with params, body := [] }, static := true }
  let params ← fd.params.foldlM (init := []) fun (ps : List Param) p => do
    pure (ps ++ [{ p with ty := ← storedType (← r.ty (after ps) p.ty) }])
  pure { fd with params, result := ← storedType (← r.ty (after params) fd.result), body := stubBody }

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

/-- Puts the declaration `sd` in the place of the struct of index `i` of the
program. -/
def setStruct (i : Nat) (sd : StructDecl) : M Unit :=
  modify fun st => { st with out := { st.out with structs := st.out.structs.set i sd } }

/-- Puts the method of index `k` of the struct that the struct `x` of the program
is into `x`, and gives the task of its body. -/
def installMethod (r : Reader) (x : Name) (k : Nat) : M (Option Task) := do
  let some (s, _) := (← get).structs.lookup x | return none
  let some sd ← instanceDecl? x s | return none
  let some fd := sd.methods[k]? | return none
  let own := ((← get).kept.lookup (x, k)).getD fd.name
  let fd := { fd with params := fd.params.map fun p => if p.ty == .struct s then { p with ty := .struct x } else p }
  let names := [("Self", Meaning.type (.struct x))]
  let sig ← stub r names { fd with name := own }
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

/-- Reads the signatures of the methods of type parameters that operations of the
language call, such as `x[i]`. The type of one may be a member of the type
parameter with such methods in turn: those are read when an expression comes to
them, up to a depth. -/
def readOperations (r : Reader) : M Unit := do
  let st ← get
  unless st.checking do return
  for (x, m, _) in st.uncalled do
    if calledByLanguage m && isArchetype st.out x && (x.splitOn "__").length < 8 then callMethod r (some x) m

/-- The struct `s` of the program with the parameters `params`, by its name
there. Its other methods stand there once something calls them
(`callMethod`), but for those that a trait promises or that the language calls,
the cases of an `enum` or a `union` (#1810), and those with parameters of their
own (`requestMethod`). -/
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
  modify fun st => { st with
    instances := (key, x) :: st.instances, structs := (x, s, params) :: st.structs
    out := { st.out with structs := st.out.structs ++
      [{ sd with name := x, fields := [], methods := [], init := none, deinit := none, replacedInits := [] }] } }
  let names := [("Self", Meaning.type (.struct x))]
  let plain (m : Name) (earlier : Nat) := (signature? source (signatureKey (some s) m earlier)).isNone
  let self (fd : FunDecl) : FunDecl :=
    { fd with params := fd.params.map fun p => if p.ty == .struct s then { p with ty := .struct x } else p }
  let sc : Scope := { names, within := declScope x, static := true }
  let fields ← sd.fields.mapM fun (f, t) => do pure (f, ← storedType (← r.ty sc t))
  let sd ← conditioned r x sd params
  let done : StructDecl := { sd with
    name := x, fields, methods := [], init := none, deinit := sd.deinit.map fun _ => stubBody, replacedInits := [] }
  setStruct i done
  let init ← sd.init.mapM (stub r names ∘ self)
  let isOpen (k : Nat) := (openInit? source sd k).isSome
  let replacedInits ← (sd.replacedInits.map self).zipIdx.mapM fun (fd, k) =>
    if isOpen k then pure (closedInit x k) else stub r names fd
  setStruct i { done with init, replacedInits }
  let promised := (conformedTraits source sd).flatMap fun tr => tr.methods.map (·.name)
  let st ← get
  let kept (k : Nat) := (st.kept.lookup (x, k)).isSome
  let methods := sd.methods.zipIdx.filter fun (fd, k) =>
    kept k || plain fd.name ((sd.methods.take k).countP (·.name == fd.name))
  let known (m : Name) := !st.waiting.any fun (y, n, _) => y == x && n == m
  let cases := (source.cases.filter (·.name == s)).flatMap fun t => t.cases.map (·.1)
  let (now, later) := methods.partition fun (fd, k) =>
    (calledByLanguage fd.name || promised.contains fd.name || cases.contains fd.name) && (!kept k || known fd.name)
  modify fun st => { st with uncalled := later.map (fun (fd, k) => (x, fd.name, k)) ++ st.uncalled }
  let tasks ← now.mapM fun (_, k) => installMethod r x k
  for t in tasks.reverse do
    if let some t := t then addTask t
  if let some body := sd.deinit then
    let fd := deinitDecl x body
    addTask ⟨.deinit i, fd, bodyNames fd names, []⟩
  for (fd, k) in (sd.replacedInits.map self).zipIdx.reverse do
    if fd.name == "__init__" && !isOpen k then addTask ⟨.replaced i k, fd, bodyNames fd names, []⟩
  if let some fd := sd.init.map self then addTask ⟨.init i, fd, bodyNames fd names, []⟩
  for key in declaredKeys source do
    if key.startsWith (s ++ ".") then
      copyDefaults r key (x ++ (key.drop s.length).toString) (defaultParams source key).1 names
  pure x

/-- The method of index `k` of the struct that the struct `x` of the program
is, which has the parameters `params` of its own, by its name there. -/
def requestMethod (r : Reader) (x : Name) (k : Nat) (params : List (Name × Meaning)) : M Name := do
  let some (s, _) := (← get).structs.lookup x | outside "a struct that is not there"
  if let some m := (← get).kept.lookup (x, k) then return m
  let some sd ← instanceDecl? x s | outside "a struct that is not there"
  let some fd := sd.methods[k]? | outside "a method that is not there"
  let key ← instanceKey s!"{x}.{fd.name}#{k}" params
  if let some m := (← get).instances.lookup key then return m
  let m ← instanceIdent fd.name params
  modify fun st => { st with instances := (key, m) :: st.instances }
  let names := params ++ [("Self", Meaning.type (.struct x))]
  let fd := { fd with params := fd.params.map fun p => if p.ty == .struct s then { p with ty := .struct x } else p }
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

/-- Puts the initializer at the index `k` of the struct that the struct `x` of
the program is, with the parameters `params` of its own, among those of `x`,
unless one takes values of the same types. -/
def requestInit (r : Reader) (x : Name) (k : Nat) (params : List (Name × Meaning)) : M Unit := do
  let some (s, _) := (← get).structs.lookup x | return
  let some fd := (← instanceDecl? x s).bind (·.replacedInits[k]?) | return
  let key ← instanceKey s!"{x}.__init__#{k}" params
  if ((← get).instances.lookup key).isSome then return
  modify fun st => { st with instances := (key, x) :: st.instances }
  let names := params ++ [("Self", Meaning.type (.struct x))]
  let fd := { fd with params := fd.params.map fun p => if p.ty == .struct s then { p with ty := .struct x } else p }
  let sig ← stub r names fd
  let i := (← get).out.structs.findIdx (·.name == x)
  let some out := (← get).out.structs[i]? | return
  if (out.replacedInits ++ out.init.toList).any fun gd => gd.params.map (·.ty) == sig.params.map (·.ty) then return
  setStruct i { out with replacedInits := out.replacedInits ++ [sig] }
  addTask ⟨.replaced i out.replacedInits.length, fd, bodyNames fd names, []⟩
  let nth (fds : List FunDecl) := overloadName "__init__" (fds.countP (·.name == "__init__"))
  let some sd ← instanceDecl? x s | return
  copyDefaults r (s ++ "." ++ nth (sd.replacedInits.take k)) (x ++ "." ++ nth out.replacedInits) fd.params names

end MojoGrimoire.Comptime
