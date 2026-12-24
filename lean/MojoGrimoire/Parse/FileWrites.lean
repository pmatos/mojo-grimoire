import MojoGrimoire.Check.Printable
import MojoGrimoire.Core.TextLayout
import MojoGrimoire.Parse.Callees
import MojoGrimoire.Parse.TemplateParts

/-!
The calls that write values to an open file (#1821): `f.write(a, b)` and
`print(a, b, file=f)`. Each writes one text, which the values give as they do
for `String` and for `print`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of `stdout` and `stderr`. -/
def outputType : Name := appliedName "BorrowedFileDescriptor" []

/-- Whether `s` is the type of an open file: the library's, not a type of the
program's own by that name. -/
def isFileHandle (prog : Program) (s : Name) : Bool :=
  (["FileHandle", "FileHandle[]", "NamedTemporaryFile", "NamedTemporaryFile[]", outputType].contains s) && (findStruct prog s).any (·.fields.any (·.1 == "$file"))

/-- Whether `s` is the library's type of paths. -/
def isLibraryPath (prog : Program) (s : Name) : Bool :=
  (s == "Path" || s == "Path[]") && (findStruct prog s).any (·.methods.any (·.name == "$open"))

/-- The arguments of a call that writes `values` with the layout `l`, whose
first one `mark` gives. The parts of a t-string are arguments of their own. -/
def fileArgs (env : TyEnv) (mark : TextLayout → Expr) (values : List Expr) (l : TextLayout := {}) : List Expr :=
  let (l', parts) := splitLayout (env.writtenArgs l values)
  mark (l'.getD l) :: parts

/-- The text that the values `values` write to a file with the layout `l`. -/
def fileText (env : TyEnv) (values : List Expr) (l : TextLayout := {}) : Expr :=
  .call "String" (fileArgs env TextLayout.fileMark values l)

/-- The call that stands for one that writes the values `values`, when one of
them has no text: `print` reports it. -/
def unwritten (prog : Program) (env : TyEnv) (values : List Expr) : Option Expr :=
  let textless := values.any fun e => (inferExpr prog env .unknown e).2.any fun t => !printable prog t
  if textless then some (.call "print" values) else none

/-- The call that writes with the arguments `args` (`fileArgs`) to the output of the
program that the place `p` holds. -/
def printToOutput (p : Place) (args : List Expr) : Expr :=
  .call "print" (args ++ [.place (.field p "$file")])

/-- The call `p.write(values)` on an open file of the type `s`. What the
program writes to one of its outputs stands there before the values die. -/
def writeToFile (prog : Program) (env : TyEnv) (s : Name) (p : Place) (values : List Expr) : Expr :=
  (unwritten prog env values).getD <|
    if s == outputType && !p matches .deref .. then
      printToOutput p (fileArgs env TextLayout.directMark values)
    else .method p (boundCallee "write") [fileText env values]

/-- The method `m` of the library's type `s` of a file or of a path, called on
`p` with `values` given by the names `names`, if it writes the text of its
values: `p.write_text(value)` takes one that has a text. -/
def writeText? (prog : Program) (env : TyEnv) (s : Name) (p : Place) (m : Name) (names : List (Option Name))
    (values : List Expr) : Option Expr :=
  match m, names, values with
  | "write", _, _ =>
    if isFileHandle prog s && names.all (·.isNone) then some (writeToFile prog env s p values) else none
  | "write_text", [none], [e] | "write_text", [some "value"], [e] =>
    if isLibraryPath prog s && (unwritten prog env [e]).isNone then
      some (.method p (boundCallee "write_text") [fileText env [e]]) else none
  | _, _, _ => none

/-- The call of `print` with the arguments `values`, given by the names
`names`, one of which is `file`, when that is an open file and `sep` and `end`
are literals; none otherwise, which is outside the subset. A new file, as in
`file=open(p, "w")`, is opened after the values, so they must be simple. -/
def printToFile (prog : Program) (env : TyEnv) (names : List (Option Name)) (values : List Expr) :
    Option Expr := do
  let given := names.zip values
  let plain := (given.filter (·.1.isNone)).map (·.2)
  let p ← match ← given.lookup (some "file") with
    | .place p => some p
    | e => if e matches .call "$stdout" [] | .call "$stderr" [] ||
          plain.all (· matches .place (.var _) | .str _ | .int _ | .bool _) then
        some (.deref "$refOutput" e) else none
  let kind := (inferExpr prog env .unknown (.place p)).2
  -- An unknown variable is reported as any other use of it.
  if kind.isNone && p matches .var _ then return .call "print" [.place p]
  let .struct s ← kind | none
  guard (isFileHandle prog s)
  let layout (x : Name) (other : String) : Option Expr := match given.lookup (some x) with
    | none => some (.str other)
    | some (.str t) => some (.str t)
    | _ => none
  let (sep, stop) := (← layout "sep" " ", ← layout "end" "\n")
  guard (given.all fun (n, e) => n.all (["file", "sep", "end"].contains ·) || (n == some "flush" && e matches .bool _))
  -- A temporary file is no output of `print`: the file stands for the text.
  if s.startsWith "NamedTemporaryFile" then return .method p "$print" [.place p]
  let layout : TextLayout := { sep := some plain.length, stop := some (plain.length + 1) }
  (unwritten prog env plain).getD <|
    if s == outputType then printToOutput p (fileArgs env TextLayout.outputMark (plain ++ [sep, stop]) layout)
    else .method p "$print" [fileText env (plain ++ [sep, stop]) layout]

end MojoGrimoire.Parse
