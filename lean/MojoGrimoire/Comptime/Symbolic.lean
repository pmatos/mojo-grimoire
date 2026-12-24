import MojoGrimoire.Comptime.Declaration

/-!
A program with compile-time code as a program without it that is valid, up
to the errors that only values tell, just when it is.

Each declaration stands in it once, as written, whether `main` reaches it or
not: a type parameter as its archetype, a type of which only the bounds are
known, and any other parameter as an unknown value of its type. A declaration
with other values, `f[3]` or `Box[Int]`, stands with its signature alone,
since its body is checked once for all. So an error in a body is reported
where the body is written, and for no call of it
(`tests/sweep/comptime-params/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A function or a method as written, with what its parameters in brackets
are in the program that is checked, and its name there. -/
structure Own where
  source : FunDecl
  key : Name
  name : Name
  sig : CtSig := {}
  params : List (Name × Meaning) := []

/-- The functions `fds` of the struct `owner`, or of the file, with their
signatures in brackets. One of several of a name that has such a signature
gets a name of its own. -/
def ownSignatures (source : Program) (owner : Option Name) (fds : List FunDecl) : List Own :=
  fds.zipIdx.map fun (fd, i) =>
    let key := signatureKey owner fd.name ((fds.take i).countP (·.name == fd.name))
    let sig := (signature? source key).getD {}
    let many := fds.countP (·.name == fd.name) > 1
    { source := fd, key, sig, name := if many && sig != {} then s!"{fd.name}__of{i}" else fd.name }

/-- Whether the types of the signature of `fd` hold nothing of compile-time
code. -/
def plainSignature (fd : FunDecl) : Bool :=
  let plain (t : Ty) := (Ty.structNames t).all fun s => (nameParts s).isNone
  plain fd.result && fd.params.all (plain ·.ty)

/-- The method `fd` of the struct `s` with its receiver of the type `Self`. -/
def ofSelf (s : Name) (fd : FunDecl) : FunDecl :=
  { fd with params := fd.params.map fun p =>
      if p.name == "self" && p.ty == .struct s then { p with ty := .struct "Self" } else p }

/-- Runs `x`, and gives the declarations that it puts next in the order. -/
def ordered (x : M Unit) : M (List Decl) := do
  x
  modifyGet fun st => (st.out.order, { st with out := { st.out with order := [] } })

/-- The program that is checked. -/
def declared (r : Reader) : M Program := do
  let source := (← get).source
  let empty (sd : StructDecl) : StructDecl := if sd.trait then plainTrait sd else
    { sd with fields := [], methods := [], init := none, deinit := none, replacedInits := [] }
  let bare (o : Own) : FunDecl := { o.source with name := o.name, params := [], result := .noneType, body := stubBody }
  let funs := ownSignatures source none source.funs
  modify fun st => { st with out :=
    { structs := source.structs.map empty, funs := funs.map bare, mark := source.mark, imported := source.imported
      cases := source.cases } }
  -- The parameters of every declaration.
  let mut before : List (List Decl) := []
  let mut owns : List (List (Name × Meaning) × List Own) := []
  modify fun st => { st with out := { st.out with markers := traitMethodMarkers source } }
  for sd in source.structs do
    let first ← if sd.trait then pure [] else ordered do
      let sig := (signature? source sd.name).getD {}
      let params ← unknownParams r sd.name sig []
      modify fun st => { st with structs := (sd.name, sd.name, params) :: st.structs }
      let key ← instanceKey sd.name params
      modify fun st => { st with instances := (key, sd.name) :: st.instances }
      declareChecks
    before := before ++ [first]
  let mut structs : List (List Own) := []
  for ((sd, i), first) in source.structs.zipIdx.zip before do
    let outer := (((← get).structs.lookup sd.name).map (·.2)).getD []
    let mut ms : List Own := []
    let mut decls := first
    if !sd.trait then
      for (o, k) in (ownSignatures source (some sd.name) sd.methods).zipIdx do
        let names := [("Self", Meaning.type (.struct sd.name))]
        let params ← unknownParams r o.key o.sig names
        if let some x := (params.map (·.1) ++ o.source.params.map (·.name)).find? (outer.lookup · |>.isSome) then
          if o.sig != {} || outer.any (·.1 == x) then addError (.duplicate x)
        if let some a := o.source.params.find? (params.lookup ·.name |>.isSome) then addError (.duplicate a.name)
        if o.sig != {} then
          let key ← instanceKey s!"{sd.name}.{o.source.name}#{k}" params
          modify fun st => { st with instances := (key, o.name) :: st.instances }
        let more ← ordered declareChecks
        decls := decls ++ more
        ms := ms ++ [{ o with params }]
    structs := structs ++ [ms]
    owns := owns ++ [(outer, ms)]
    before := before.set i decls
  let mut funs' : List Own := []
  let mut beforeFuns : List (List Decl) := []
  for (o, i) in funs.zipIdx do
    let mut params : List (Name × Meaning) := []
    params ← unknownParams r o.key o.sig []
    if let some a := o.source.params.find? (params.lookup ·.name |>.isSome) then addError (.duplicate a.name)
    let key ← instanceKey s!"{o.source.name}#{i}" params
    modify fun st => { st with instances := (key, o.name) :: st.instances }
    beforeFuns := beforeFuns ++ [← ordered declareChecks]
    funs' := funs' ++ [{ o with params }]
  -- The signatures: first those that need no value.
  let putFun (i : Nat) (fd : FunDecl) : M Unit :=
    modify fun st => { st with out := { st.out with funs := st.out.funs.set i fd } }
  let setFun (plain : Bool) : M Unit := do
    for (o, i) in funs'.zipIdx do
      if plainSignature o.source == plain then
        putFun i (← stub r o.params { o.source with name := o.name } (.func i))
  setFun true
  let methodStubs (sd : StructDecl) (i : Nat) (all : Bool) : M (List FunDecl) := do
    let ms := ((structs[i]?).getD []).zipIdx.filter fun (o, _) => all || plainSignature o.source
    ms.mapM fun (o, j) => stub r (o.params ++ [("Self", Meaning.type (.struct sd.name))])
      { ofSelf sd.name o.source with name := o.name } (.method sd.name j)
  for (sd, i) in source.structs.zipIdx do
    unless sd.trait do setStruct i { sd with methods := ← methodStubs sd i false }
  for (sd, i) in source.structs.zipIdx do
    unless sd.trait do
      let names := [("Self", Meaning.type (.struct sd.name))]
      let sc : Scope := { names, within := declScope sd.name, static := true }
      let fields ← sd.fields.mapM fun (f, t) => do pure (f, ← noting (.fields sd.name) f (r.ty sc t))
      let outer := (((← get).structs.lookup sd.name).map (·.2)).getD []
      let twice := (repeatedMember source sd (outer.map (·.1))).toList.flatMap fun x => [(x, .int), (x, .int)]
      setStruct i { sd with
        fields := fields ++ twice, methods := ← methodStubs sd i false, init := none, deinit := sd.deinit.map fun _ => stubBody, replacedInits := [] }
  for (sd, i) in source.structs.zipIdx do
    unless sd.trait do
      let names := [("Self", Meaning.type (.struct sd.name))]
      let ms := (structs[i]?).getD []
      let init ← sd.init.mapM fun fd => stub r names (ofSelf sd.name fd) (.init sd.name 0)
      let replacedInits ← (sd.replacedInits.zipIdx 1).mapM fun (fd, k) =>
        stub r names (ofSelf sd.name fd) (.init sd.name k)
      let methods ← methodStubs sd i true
      let statics := sd.statics ++ (ms.filter fun o => sd.statics.contains o.source.name).map (·.name)
      let some done := (← get).out.structs[i]? | pure ()
      setStruct i { done with init, replacedInits, methods, statics := statics.eraseDups }
  setFun false
  -- The constants, the default values, the claims and the bodies.
  repeatedConstants
  for sd in source.structs do
    for tr in if sd.trait then [sd] else conformedTraits source sd do
      if let some x := repeatedMember source tr [] then
        let _ ← declareCheck tr.name (.twice sd.name) [← errorStmt (.duplicate x)]
  for tr in source.structs do
    if tr.trait then
      for c in source.constants do
        if c.owner == some tr.name && c.value.isNone && isPlainType source c.ty then
          let _ ← declareCheck tr.name (.member tr.name c.before) [.decl "check__type" c.ty none]
  let mut order : List Decl := []
  let decls := if source.order.isEmpty then
      (source.structs.zipIdx.map fun (sd, i) => Decl.struct i sd.defaultMembers) ++
        (List.range source.funs.length).map .func
    else source.order
  -- What stands inside a body comes before the declaration.
  let body (slot : Slot) (fd : FunDecl) (names : List (Name × Meaning)) (facts : List Claim)
      (own : List Name) : M (List Decl) := ordered do
    modify fun st => { st with own }
    readTask r { slot, source := fd, names := bodyNames fd names, facts }
  for (d, at_) in decls.zipIdx do
    order := order ++ (← ordered (declaredConstants r none [] (·.before == at_)))
    match d with
    | .struct i _ =>
      order := order ++ (before[i]?).getD []
      let some sd := source.structs[i]? | pure ()
      let names := (← calledIn sd.name) ++ [("Self", Meaning.type (.struct sd.name))]
      let (outer, ms) := (owns[i]?).getD ([], [])
      -- What a trait gives its parameters, and what a struct takes from it.
      let given := source.defaults.filterMap fun (x, _) =>
        if sd.trait && x.startsWith (sd.name ++ ".") then some (x, x, (defaultParams source x).1) else none
      order := order ++ (← ordered do
        let constants := sd.trait && source.constants.any fun c => c.owner == some sd.name && c.value.isSome
        if constants || !given.isEmpty then
          -- In a trait, `Self` is any type that has the trait.
          let self := boundedType (← get).out sd.name "Self" [sd.name]
          modify fun st => { st with out := { st.out with structs := st.out.structs ++ [self] } }
          declaredConstants r (some sd.name) [("Self", .type (.struct self.name))] (·.value.isSome)
          for (x, key, ps) in given do
            copyDefaults r key x ps [("Self", .type (.struct self.name))] true (memberSite sd x)
        -- The methods that a struct takes from a trait come after its own.
        for ((x, key, ps), j) in (if sd.trait then [] else inheritedKeys source sd).zipIdx sd.methods.length do
          copyDefaults r key x ps names true (some (.method sd.name j))
        declareChecks sd.name (.member sd.name sd.methods.length))
      unless sd.trait do
        let sig := (signature? source sd.name).getD {}
        order := order ++ (← ordered do
          declaredConstants r (some sd.name) names fun _ => true
          declaredPromises r sd
          declareChecks sd.name (.promised sd.name)
          for x in declaredKeys source do
            if x == sd.name || x.startsWith (sd.name ++ ".") then
              copyDefaults r x x (defaultParams source x).1 names true (memberSite sd x))
        let facts ← declaredClaims r sd.name sig outer [] []
        for (fd, k) in sd.replacedInits.zipIdx do
          if fd.name == "__init__" then order := order ++ (← body (.replaced i k) fd names facts [])
        if let some fd := sd.init then order := order ++ (← body (.init i) fd names facts [])
        if let some b := sd.deinit then order := order ++ (← body (.deinit i) (deinitDecl sd.name b) names facts [])
        for (o, k) in ms.zipIdx do
          let facts ← declaredClaims r o.key o.sig o.params names facts o.source.params
          order := order ++ (← body (.method i k) o.source (o.params ++ calledNames o.sig o.params ++ names) facts (o.params.map (·.1)))
        order := order ++ (← ordered declareChecks)
      order := order ++ [d]
    | .func i =>
      order := order ++ (beforeFuns[i]?).getD []
      let some o := funs'[i]? | pure ()
      let facts ← declaredClaims r o.key o.sig o.params [] [] o.source.params
      let nth (fds : List FunDecl) (y : Name) := (fds.take i).countP (·.name == y)
      copyDefaults r (overloadName o.source.name (nth source.funs o.source.name))
        (overloadName o.name (nth (← get).out.funs o.name)) o.source.params o.params true (some (.func i))
      order := order ++ (← ordered declareChecks)
      order := order ++ (← body (.func i) o.source (o.params ++ calledNames o.sig o.params) facts (o.params.map (·.1)))
      order := order ++ [d]
  order := order ++ (← ordered (declaredConstants r none [] (·.before ≥ decls.length)))
  let out := (← get).out
  let hasStruct (i : Nat) := order.any fun | .struct j _ => i == j | _ => false
  let hasFun (i : Nat) := order.any fun | .func j => i == j | _ => false
  let restStructs := (out.structs.zipIdx.filter fun (_, i) => !hasStruct i).map fun (sd, i) =>
    Decl.struct i sd.defaultMembers
  let restFuns := ((List.range out.funs.length).filter (!hasFun ·)).map Decl.func
  pure { out with order := order ++ restStructs ++ restFuns }

/-- The program with `String` for the type of a string literal that is known at
compile time. -/
def withStrings (prog : Program) : Program :=
  let ty := Ty.substStructs [("StaticString", .string), (staticName, .string)]
  let prog := mapFuns prog (FunDecl.mapIn ty id)
  { prog with structs := prog.structs.map fun sd => { sd with fields := sd.fields.map fun (f, t) => (f, ty t) } }

/-- The program `terms` as its errors of what each path does with its variables
are found: first those of the closures, the last one made first, then those
of the functions and the methods, then those of the plain functions inside
others. -/
def lateOrder (st : State) (terms : Program) : Program :=
  if st.headCopies.isEmpty then terms else
  let name (d : Decl) : Name := match d with
    | .func i => ((terms.funs[i]?).map (·.name)).getD ""
    | .struct i _ => ((terms.structs[i]?).map (·.name)).getD ""
  let rest := terms.order.filter fun d => !(st.headCopies ++ st.made ++ st.nestedFuns).contains (name d)
  { terms with
    funs := terms.funs.map fun fd => if st.headCopies.contains fd.name then { fd with body := stubBody } else fd
    order := st.made.filterMap (fun c => terms.order.find? (name · == c)) ++ rest ++
      st.nestedFuns.reverse.filterMap (fun g => terms.order.find? (name · == g)) ++
      terms.order.filter (st.headCopies.contains ∘ name) }

/-- The closure whose body, the declaration `d`, has an error at the variable
at `p` that it captures by `var`, a field of the closure, if one does. -/
def closureOf? (st : State) (d : Name) (p : Place) : Option Name :=
  if rootOf p == "self" then st.made.find? fun c => (methodCallee c "").isPrefixOf d else none

/-- What the rejection `r` means where the body of a closure changes a variable
that it captures by `var`: that is outside the subset (#937). -/
def closureError (st : State) (r : Rejection) : Stop :=
  match r.error with
  | .immutablePlace p =>
    if (closureOf? st r.decl p).isSome then .outside "a closure that changes a variable that it captures by `var`"
    else .rejected r
  | _ => .rejected r

/-- The program `terms` where the body of the closure `c` may move away what the
closure holds, as a method may move a part of a receiver that it changes, and
is then left without it. The body stands there as the function `c.body`. -/
def withMovable (st : State) (terms : Program) (c : Name) : State × Program :=
  let body := c ++ ".body"
  ({ st with headCopies := st.headCopies.erase body, made := st.made.map fun d => if d == c then body else d },
    { terms with
      funs := terms.funs.map fun fd => if fd.name != body then fd else
        { fd with params := fd.params.map fun p => if p.name == "self" then { p with conv := .mutable } else p }
      structs := terms.structs.map fun sd => if sd.name != c then sd else
        { sd with methods := sd.methods.map ({ · with body := stubBody }) } })

/-- The first error of the program `source` that its declarations have, for
all values of their parameters: one of the types, or else one of what each
path does with its variables. Otherwise what the pass found, such as what is known of its conditions.
`uncovered` finds a construct outside the subset. -/
def checkDeclared (uncovered : Program → Option String) (source : Program) : Except Stop State := do
  let (prog, st) ← (declared (reader readerFuel)).run { source, checking := true }
  if let some what := uncovered (withStrings prog) then throw (.outside what)
  let terms := inferRaw (withStrings prog)
  let checks (st : State) (terms : Program) : Except Rejection Unit := do
    let missing ← checkDecls terms false st.checks
    if let some e := st.moves.head? then throw e
    let (reached, kept) := flowPart (lateOrder st terms) st.unchosen
    checkFlow reached false (missing.filter (kept ·.decl))
  let checked : Except Rejection Unit := match checks st terms with
    | .error r => match r.error with
      | .transferFromBorrowed p => match closureOf? st r.decl p with
        | some c =>
          let (st, terms) := withMovable st terms c
          match checks st terms with
          | .ok () => .error { r with error := .immutablePlace p }
          | e => e
        | none => .error r
      | _ => .error r
    | .ok () => .ok ()
  checked.mapError fun r => closureError st (unmarked st r)
  pure st

/-- The program without compile-time code that runs as `source` does, where
`uncovered` finds a construct outside the subset. -/
def expand (uncovered : Program → Option String) (source : Program) : Except Stop Program := do
  let source := numbered source
  let found ← checkDeclared uncovered (withOpened source)
  let (prog, st) ← (reached (reader readerFuel)).run
    { source := withOpened (withDefaults source), checking := false, decided := found.decided, viaTrait := found.viaTrait }
  if let some r := usedMark prog st.marks then throw (.rejected r)
  if let some what := uncovered prog then throw (.outside what)
  if prog.structs.any (writesNoName prog) then throw (.outside "a struct that writes its name with a parameter that has no text")
  pure prog

end MojoGrimoire.Comptime
