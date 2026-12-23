import MojoGrimoire.Comptime.Symbolic

/-!
A program with compile-time code, checked and replaced by one without it.

The first pass checks every declaration for all values of its parameters
(`declared`); the second copies what `main` reaches (`reached`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The program with `String` for the type of a string literal that is known at
compile time. -/
def withStrings (prog : Program) : Program :=
  let ty := Ty.substStructs [("StaticString", .string)]
  let prog := mapFuns prog (FunDecl.mapIn ty id)
  { prog with structs := prog.structs.map fun sd => { sd with fields := sd.fields.map fun (f, t) => (f, ty t) } }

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

/-- The first error of the program `source` that its declarations have, for
all values of their parameters, with what the traits give the structs: one of the types, or else one of what each
path does with its variables. Otherwise what the pass found, such as what is known of its conditions.
`uncovered` finds a construct outside the subset. -/
def checkDeclared (uncovered : Program → Option String) (source : Program) : Except Stop State := do
  let (prog, st) ← (declared (reader readerFuel)).run
    { source := withDefaults source true, checking := true, declaredMethods := source.structs.map fun sd => (sd.name, sd.methods.length) }
  if let some what := uncovered (withStrings prog) then throw (.outside what)
  let terms := inferRaw (withStrings prog)
  let checks : Except Rejection Unit := do
    let missing ← checkTypes terms false
    if let some r := st.late.find? (·.error matches .uncopyableField ..) then throw r
    checkTraitRequirements { terms with structs := terms.structs.map (unconditional st) }
    -- A member that a trait declares again with another type comes last.
    let (again, late) := st.late.partition (·.error matches .duplicate _)
    if let some r := (late ++ again).head? then throw r
    let (reached, kept) := flowPart terms st.unchosen
    checkFlow reached false (missing.filter (kept ·.decl))
  checks.mapError fun r => .rejected (lackingWhere st (unmarked st.marks r))
  pure st

/-- The rejection of the program `prog`, some of whose default values stand for
the errors `marks` (`defaultValue`), if a call uses one of these. -/
def usedMark (prog : Program) (marks : List (Name × CheckError)) : Option Rejection :=
  if marks.isEmpty then none else
  let prog := inferRaw prog
  let fds := prog.funs ++ prog.structs.flatMap fun sd =>
    sd.init.toList ++ sd.replacedInits ++ sd.methods ++ (sd.deinit.map (deinitDecl sd.name)).toList
  fds.findSome? fun fd => (Stmt.blockCallNames fd.body).findSome? fun x =>
    (marks.lookup x).map fun e => ⟨fd.name, e⟩

/-- Whether some struct of `p` has a method for the same calls as a default of
one of its traits, but with another result: a call through the trait takes the
default then, and any other call is ambiguous. -/
def hidesDefault (p : Program) : Bool :=
  let called (m : Name) := timesNamed p.print m > (p.structs.map fun sd => sd.methods.countP (·.name == m)).sum
  p.structs.any fun sd => !sd.trait && (conformedTraits p sd).any fun tr => tr.methods.zipIdx.any fun (fd, k) =>
    !tr.requires fd && called fd.name && sd.methods.zipIdx.any fun (gd, j) =>
      let own := FunDecl.renameStruct tr.name sd.name fd
      sameCall p sd own gd ((signature? p (methodKey tr k)).getD {}) ((signature? p (methodKey sd j)).getD {}) &&
        tr.statics.contains fd.name == sd.statics.contains gd.name && typeIn p sd own.result != typeIn p sd gd.result

/-- The program without compile-time code that runs as `source` does, where
`uncovered` finds a construct outside the subset. -/
def expand (uncovered : Program → Option String) (source : Program) : Except Stop Program := do
  let source := withOpenInits (withNamedTraits (numbered source))
  let found ← checkDeclared uncovered (withOpened source)
  if hidesDefault source then throw (.outside "a method in the place of a default with another result")
  let (prog, st) ← (reached (reader readerFuel)).run
    { source := withOpened (withDefaults source false), checking := false, decided := found.decided, viaTrait := found.viaTrait }
  let prog := withStrings prog
  if let some r := usedMark prog st.marks then throw (.rejected r)
  if let some what := uncovered prog then throw (.outside what)
  if prog.structs.any (writesNoName prog) then throw (.outside "a struct that writes its name with a parameter that has no text")
  pure prog

end MojoGrimoire.Comptime
