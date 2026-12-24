import MojoGrimoire.Comptime.Symbolic

/-!
The program without compile-time code that a program with it stands for, once
every declaration is valid for all values of its parameters
(`MojoGrimoire.Comptime.Symbolic`).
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

/-- The first error of the types of the program `source` that its declarations
have, as `checkDeclared` finds it, but for a missing constant that a trait
promises, which comes after all of them. -/
def declaredTypeError (uncovered : Program → Option String) (source : Program) : Option Rejection :=
  match (declared (reader readerFuel)).run { source := withOpened (numbered source), checking := true, cut := true } with
  | .error _ => none
  | .ok (prog, st) =>
    if (uncovered (withStrings prog)).isSome then none else
    match checkDecls (inferRaw (withStrings prog)) false with
    | .error r => some (unmarked st.marks r)
    | .ok _ => none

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
