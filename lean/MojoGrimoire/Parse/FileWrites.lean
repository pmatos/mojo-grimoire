import MojoGrimoire.Check.Printable
import MojoGrimoire.Core.TextLayout
import MojoGrimoire.Parse.Callees
import MojoGrimoire.Parse.MethodReferences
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
`p` with `values` given by the names `names`, if it is one that stands for another
call: one that writes the text of its values, where `p.write_text(value)` takes one that
has a text, or `p.parts()`. -/
def fileMethod? (prog : Program) (env : TyEnv) (s : Name) (p : Place) (m : Name) (names : List (Option Name))
    (values : List Expr) : Option Expr :=
  match m, names, values with
  -- The parts of a path are views of its text.
  | "parts", _, [] => if isLibraryPath prog s then some (.method (.field p "path") "split" [.str "/"]) else none
  | "parts", _, _ => if isLibraryPath prog s then some (.call (misboundCallee .extra) values) else none
  | "write", _, _ =>
    if isFileHandle prog s && names.all (·.isNone) then some (writeToFile prog env s p values) else none
  | "write_text", [none], [e] | "write_text", [some "value"], [e] =>
    if isLibraryPath prog s && (unwritten prog env [e]).isNone then
      some (.method p (boundCallee "write_text") [fileText env [e]]) else none
  | _, _, _ => none

/-- The call that stands for a `print` of the values `plain` in which a value of the type
`t` is given for one of the type `u`. What is wrong with a value of `plain` comes first. -/
def misfitPrint (prog : Program) (env : TyEnv) (plain : List Expr) (t u : Ty) : Expr :=
  if plain.any fun e => (inferExpr prog env .unknown e).2.isNone then .call "print" plain
  else (unwritten prog env plain).getD (.call misraisedCall [typeOperand t, typeOperand u])

/-- The call of `print` with the arguments `values`, given by the names
`names`, one of which is `file`, when that is an open file and `sep` and `end`
are literals. A value of a type that does not fit one of these is a mismatch; none
otherwise, which is outside the subset. A new file, as in
`file=open(p, "w")`, is opened after the values, so they must be simple. -/
def printToFile (prog : Program) (env : TyEnv) (names : List (Option Name)) (values : List Expr) :
    Option Expr := do
  let given := names.zip values
  let plain := (given.filter (·.1.isNone)).map (·.2)
  let file ← given.lookup (some "file")
  let kind := (inferExpr prog env .unknown file).2
  -- The name of a function, or of anything else that needs no import, is no file.
  if let (none, .place (.var x)) := (kind, file) then
    -- An unknown variable is reported as any other use of it.
    return if builtinName prog x then misfitPrint prog env plain .unknown .unknown else .call "print" [file]
  if kind.isNone && (inferExpr prog env .unknown file).1 matches .funRef _ then
    return misfitPrint prog env plain .unknown .unknown
  let kind ← kind.filter (· != .unknown)
  -- The type of the outputs is declared only where a program names one.
  let output := if (findStruct prog outputType).isSome then .struct outputType else .noneType
  let .struct s := kind | return misfitPrint prog env plain kind output
  if !isFileHandle prog s then return misfitPrint prog env plain kind output
  let p ← match file with
    | .place p => some p
    | e => if e matches .call "$stdout" [] | .call "$stderr" [] | .call "$stdin" [] ||
          plain.all (· matches .place (.var _) | .str _ | .int _ | .bool _) then
        some (.deref "$refOutput" e) else none
  let apart := ["sep", "end"].filterMap fun x => (given.lookup (some x)).bind fun e => (inferExpr prog env .unknown e).2
  if let some t := apart.find? (· matches .num _ | .bool) then return misfitPrint prog env plain t .string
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
