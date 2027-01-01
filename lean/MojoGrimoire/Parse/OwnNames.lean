import MojoGrimoire.Parse.ModuleRename

/-!
Which programs of one file are read like those of several (#1597).

A name may be declared again: one of the prelude in a file, one of a file in
a function, and a parameter in brackets in a block of its function. Each use
then means the nearest declaration before it. The renaming of a program of
several files (`MojoGrimoire.Parse.ModuleRename`) gives each declaration a name
of its own, so a program of one file that declares a name again goes through
it too. So does one with an error in the text of the file, since a name
declared twice before that error is reported first.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The names of the parameters in the list `ts`. -/
def listedParams (ts : List Token) : List Name :=
  (splitParts (.sym ",") ts.length ts).filterMap fun p =>
    (patternNames (p.takeWhile (·.tok != .sym ":"))).getLast?

/-- What a declaration, or one inside it, declares again if something else has
the name: the parameters in brackets, those in parentheses, the variables and
the constants. -/
structure InnerNames where
  brackets : List Name := []
  arguments : List Name := []
  variables : List Name := []
  constants : List Name := []

/-- The parameters after the name of a function or a type, before `ts`. -/
def headerNames (ts : List Token) : List Name × List Name :=
  let group (opening : String) (ts : List Token) : List Name × List Token :=
    match ts with
    | t :: more => if t.tok == .sym opening then
        let (inside, after) := splitGroup more
        (listedParams inside, after.drop 1)
      else ([], ts)
    | [] => ([], [])
  let (brackets, rest) := group "[" ts
  (brackets, (group "(" rest).1)

/-- The names that the tokens `ts` of a declaration declare. -/
def innerNames (names : InnerNames) : List Token → InnerNames
  | [] => names
  | t :: ts =>
    let next := ts.head?.map (·.tok)
    match t.tok, next with
    | Tok.ident "def", some (Tok.ident x) =>
      let (brackets, arguments) := headerNames (ts.drop 1)
      innerNames { names with brackets := brackets ++ names.brackets, arguments := arguments ++ names.arguments
                              variables := x :: names.variables } ts
    | .ident "struct", _ | .ident "trait", _ =>
      innerNames { names with brackets := (headerNames (ts.drop 1)).1 ++ names.brackets } ts
    | .ident "var", _ =>
      let target := (ts.takeWhile fun t => ![.sym "=", .sym ":", .newline].contains t.tok)
      innerNames { names with variables := patternNames target ++ names.variables } ts
    | Tok.ident "comptime", some (Tok.ident x) => innerNames { names with constants := x :: names.constants } ts
    | _, _ => innerNames names ts

/-- Whether the item `i` declares inside it a name again that needs one of its
own, where the file declares the names `file`. -/
def declaresAgain (file : List Name) (i : Item) : Bool :=
  let inner := innerNames {} i.tokens
  let constants := inner.constants.filter (i.form != .declares .constant ·)
  inner.brackets.any (fun p => inPrelude p || file.contains p || inner.variables.contains p || constants.contains p) ||
    inner.arguments.any file.contains || constants.any inPrelude || inner.variables.contains "Self"

/-- Whether the program of one file with the items `text` needs a name of its
own for some declaration, or its error put in order with a name declared
twice. -/
def needsOwnNames (text : FileItems) : Bool :=
  let file := text.items.filterMap fun i => match i.form with
    | .declares _ x => some x
    | _ => none
  -- `comptime _ = 3` names nothing.
  let types := text.items.filterMap fun i => match i.form with
    | .declares .function _ | .imports _ | .extends _ | .declares .constant "_" => none
    | .declares _ x => some x
  let repeated := types.any fun x => x == "std" || file.count x > 1
  file.any inPrelude || text.error.isSome && repeated || text.items.any (declaresAgain types)

end MojoGrimoire.Parse
