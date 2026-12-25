import MojoGrimoire.Comptime.Symbolic

/-!
The program without compile-time code that a program with it stands for, once
every declaration is valid for all values of its parameters
(`MojoGrimoire.Comptime.Symbolic`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The program `prog` with `ty` applied to the types that its functions and the
fields of its structs name. -/
def mapTypes (prog : Program) (ty : Ty → Ty) : Program :=
  let prog := mapFuns prog (FunDecl.mapIn ty id)
  { prog with structs := prog.structs.map fun sd => { sd with fields := sd.fields.map fun (f, t) => (f, ty t) } }

/-- The program with `String` for the type of a string literal that is known at
compile time. A parameter of a function that stands alone under its name keeps
its type, since a text for C is made of a `StaticString` that is only read
(#2086). -/
def withStrings (prog : Program) : Program :=
  let ty := Ty.substStructs [("StaticString", .string), (staticName, .string)]
  let alone (fd : FunDecl) : Bool :=
    fd.params.any (isStaticString ·.ty) && prog.funs.countP (baseName ·.name == baseName fd.name) == 1 &&
      ((prog.defaults.lookup fd.name).getD []).isEmpty
  let prog := mapFuns prog fun fd =>
    let mapped := FunDecl.mapIn ty id fd
    if alone fd then { mapped with params := fd.params } else mapped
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

/-- The rejection that comes before `r`, the first one that `check` finds in the
program `terms`. A function named as a type or as the target of an assignment has
its signature and its default values read first (#1595), whose code of compile time
the functions of which `isCheck` holds check. -/
def signatureFirst (isCheck : Name → Bool) (check : Program → Except Rejection Unit) (terms : Program) (r : Rejection) : Rejection :=
  let read (g : Name) : Rejection :=
    let isRead (d : Decl) : Bool := match d with
      | .func i => (terms.funs[i]?).any (·.name == g)
      | .struct .. => false
    if !terms.funs.any (·.name == g) then r else
    let alone := { terms with
      funs := terms.funs.map fun fd => if isCheck fd.name then fd else if fd.name == g then { fd with body := stubBody } else
        { fd with params := [], result := .noneType, body := stubBody }
      structs := terms.structs.map fun sd => if sd.name == r.decl then { sd with fields := [], init := none } else sd
      order := terms.order.filter isRead ++ terms.order.filter (!isRead ·) }
    match check alone with
    | .error first => if first.decl == g then first else r
    | .ok () => r
  match r.error with
  | .valueAsType g | .immutablePlace (.var g) => read g
  | _ => r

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

/-- Whether the struct `x` of the program is `Writable` and has parameters. A
field of it need not be `Writable` until the struct is written. -/
def writtenByFields (st : State) (x : Name) : Bool :=
  match st.structs.lookup x with
  | some (_, params) => !params.isEmpty && conformsTo st.out (.struct x) "Writable"
  | none => false

/-- The rejection `r` for a method that is not there, as that for its `where`
when it has one that does not hold. -/
def lackingWhere (st : State) (r : Rejection) : Rejection :=
  let lacks (x : Name) (ms : List Name) : Rejection :=
    match st.missing.find? fun (y, m, _) => x == y && ms.contains m with
    | some (_, _, e) => { r with error := e }
    | none => r
  match r.error with
  | .missingMethod (.struct x) m | .unknownAttribute x m => lacks x [m]
  | .notCopyable (.struct x) => lacks x ["copy"]
  | .notAList (.struct x) => lacks x ["__getitem__", "__len__", "__setitem__"]
  | .notPrintable (.struct x) =>
    if writtenByFields st x then { r with error := .violatedConstraint (.struct "write_to") "where" } else r
  | _ => r

/-- The first error of the types of the declarations `terms`, as inference gives
them, and otherwise what is known of each path. A field that cannot be copied
comes before what the traits of a struct require. -/
def declarationTypes (st : State) (terms : Program) : Except Rejection (List Rejection) := do
  let field := st.late.find? (·.error matches .uncopyableField ..)
  let missing ← checkDecls terms false st.checks fun _ =>
    unless field.isSome do checkTraitRequirements { terms with structs := terms.structs.map (unconditional st) }
  if let some r := field then throw r
  pure missing

/-- What the pass that checks every declaration of the program `source` starts
with: each struct has the default methods of its traits (`withDefaults`), whose
bodies are checked where the traits stand. -/
def checkedState (source : Program) : State :=
  { source := (withOpened (withDefaults source true)).indexed, checking := true
    declaredMethods := source.structs.map fun sd => (sd.name, sd.methods.length) }

/-- The first error of the program `source` that its declarations have, for
all values of their parameters: one of the types, or else one of what each
path does with its variables. Otherwise what the pass found, such as what is known of its conditions.
`uncovered` finds a construct outside the subset. -/
def checkDeclared (uncovered : Program → Option String) (source : Program) : Except Stop State := do
  let (prog, st) ← (declared (reader readerFuel)).run (checkedState source)
  if let some what := uncovered (withStrings prog) then throw (.outside what)
  let terms := inferRaw (withStrings prog)
  let checks (st : State) (terms : Program) : Except Rejection Unit := do
    let missing ← declarationTypes st terms
    -- A member that a trait declares again with another type comes last.
    let (again, late) := st.late.partition (·.error matches .duplicate _)
    if let some r := (late ++ again).head? then throw r
    if let some e := st.moves.head? then throw e
    let defaults := source.defaults.map fun (key, ds) => (key, ds.map fun (_, e) => Stmt.expr e)
    let (reached, kept) := flowPart (lateOrder st terms) (st.unchosen ++ defaults)
    let abandoned := abandonedAtBody terms (Thunk.mk fun _ => edgedProgram terms)
    checkFlow reached false (missing.filter (kept ·.decl)) fun w =>
      if declares source ((dotParts w).headD "") then abandoned w else none
  let checked : Except Rejection Unit := match checks st terms with
    | .error r => match r.error with
      | .transferFromBorrowed p => match closureOf? st r.decl p with
        | some c =>
          let (st, terms) := withMovable st terms c
          match checks st terms with
          | .ok () => .error { r with error := .immutablePlace p }
          | e => e
        | none => .error r
      | _ => .error (signatureFirst (fun f => st.checks.turns.any (·.1 == f)) (fun p => (checks st p).mapError (unmarked st)) terms (unmarked st r))
    | .ok () => .ok ()
  checked.mapError fun r => closureError st (lackingWhere st (unmarked st r))
  pure st

/-- The first error of the types of the program `source` that its declarations
have, as `checkDeclared` finds it, but for a missing constant that a trait
promises, which comes after all of them. -/
def declaredTypeError (uncovered : Program → Option String) (source : Program) : Option Rejection :=
  match (declared (reader readerFuel)).run { checkedState (withNamedTraits (withLiteralTexts (numbered source))) with cut := true } with
  | .error _ => none
  | .ok (prog, st) =>
    if (uncovered (withStrings prog)).isSome then none else
    match declarationTypes st (inferRaw (withStrings prog)) with
    | .error r => some (lackingWhere st (unmarked st r))
    | .ok _ => none

/-- Whether some struct of `p` has a method for the same calls as a default of
one of its traits, but with another result: a call through the trait takes the
default then, and any other call is ambiguous. -/
def hidesDefault (p : Program) : Bool :=
  let called (m : Name) := timesNamed p.print m > (p.structs.map fun sd => sd.methods.countP (·.name == m)).sum
  p.structs.any fun sd => !sd.trait && (conformedTraits p sd).any fun tr => tr.methods.zipIdx.any fun (fd, k) =>
    !tr.requires fd && called fd.name && sd.methods.zipIdx.any fun (gd, j) =>
      let own := FunDecl.renameStruct tr.name sd.name fd
      sameCall p sd own gd ((signature? p (methodKey tr k)).getD {}) ((signature? p (methodKey sd j)).getD {}) &&
        tr.staticAt k == sd.staticAt j && typeIn p sd own.result != typeIn p sd gd.result

/-- The program without compile-time code that runs as `source` does, where
`uncovered` finds a construct outside the subset. -/
def expand (uncovered : Program → Option String) (source : Program) : Except Stop Program := do
  let source := withNamedTraits (withLiteralTexts (numbered source))
  for sd in source.structs do
    -- Which argument such an initializer converts is known only after this pass.
    if (initSignatures source sd).zipIdx.any fun ((_, sig), i) => sig != {} && sd.implicitInits.contains i then
      throw (.outside "a conversion by an initializer with parameters in brackets")
  let found ← checkDeclared uncovered source
  if hidesDefault source then throw (.outside "a method in the place of a default with another result")
  let (prog, st) ← (reached (reader readerFuel)).run
    { source := (withAnyWriters (withOpened (withDefaults source false))).indexed, checking := false, decided := found.decided, viaTrait := found.viaTrait
      chosen := found.chosen }
  let prog := mapTypes prog (Ty.substStructs [("StaticString", staticText)])
  if let some r := usedMark prog st.marks then throw (.rejected r)
  if let some what := uncovered prog then throw (.outside what)
  if prog.structs.any (writesNoName prog) then throw (.outside "a struct that writes its name with a parameter that has no text")
  pure prog

end MojoGrimoire.Comptime
