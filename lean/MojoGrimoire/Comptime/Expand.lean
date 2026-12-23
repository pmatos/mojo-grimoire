import MojoGrimoire.Comptime.Symbolic

/-!
The program without compile-time code that a program is: its declarations are
checked for all values of their parameters, and then those that `main` reaches
are copied, for the values that they have there.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The program with `String` for the type of a string literal that is known at
compile time. -/
def withStrings (prog : Program) : Program :=
  let ty := Ty.substStructs [("StaticString", .string), (staticName, .string)]
  let prog := mapFuns prog (FunDecl.mapIn ty id)
  { prog with structs := prog.structs.map fun sd => { sd with fields := sd.fields.map fun (f, t) => (f, ty t) } }

/-- The first error of the program `source` that its declarations have, for
all values of their parameters: one of the types, or else one of what each
path does with its variables. Otherwise what the pass found, such as what is known of its conditions.
`uncovered` finds a construct outside the subset. -/
def checkDeclared (uncovered : Program → Option String) (source : Program) : Except Stop State := do
  let (prog, st) ← (declared (reader readerFuel)).run { source, checking := true }
  if let some what := uncovered (withStrings prog) then throw (.outside what)
  let terms := inferRaw (withStrings prog)
  let checks : Except Rejection Unit := do
    let missing ← checkDecls terms false
    let (reached, kept) := flowPart terms st.unchosen
    checkFlow reached false (missing.filter (kept ·.decl))
  checks.mapError fun r => .rejected (unmarked st.marks r)
  pure st

/-- The program without compile-time code that runs as `source` does, where
`uncovered` finds a construct outside the subset. -/
def expand (uncovered : Program → Option String) (source : Program) : Except Stop Program := do
  let source := numbered source
  for sd in source.structs do
    -- Which argument such an initializer converts is known only after this pass.
    if (initSignatures source sd).zipIdx.any fun ((_, sig), i) => sig != {} && sd.implicitInits.contains i then
      throw (.outside "a conversion by an initializer with parameters in brackets")
  let found ← checkDeclared uncovered (withOpened source)
  let (prog, st) ← (reached (reader readerFuel)).run
    { source := withOpened (withDefaults source), checking := false, decided := found.decided, viaTrait := found.viaTrait, chosen := found.chosen }
  if let some r := usedMark prog st.marks then throw (.rejected r)
  if let some what := uncovered prog then throw (.outside what)
  if prog.structs.any (writesNoName prog) then throw (.outside "a struct that writes its name with a parameter that has no text")
  pure prog

end MojoGrimoire.Comptime
