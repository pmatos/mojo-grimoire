import MojoGrimoire.Check.Printable
import MojoGrimoire.Core.TextLayout
import MojoGrimoire.Core.TypeLayout
import MojoGrimoire.Parse.Callees
import MojoGrimoire.Parse.DescriptorSource
import MojoGrimoire.Parse.MethodReferences
import MojoGrimoire.Parse.TemplateParts

/-!
The calls that write values to an open file (#1821): `f.write(a, b)` and
`print(a, b, file=f)`. Each writes one text, which the values give as they do
for `String` and for `print`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether `s` is the type of an open file: the library's, not a type of the
program's own by that name. -/
def isFileHandle (prog : Program) (s : Name) : Bool :=
  ["FileHandle", "FileHandle[]", "NamedTemporaryFile", "NamedTemporaryFile[]"].contains s && (findStruct prog s).any (·.fields.any (·.1 == "$file"))

/-- The text that the values `values` write to a file with the layout `l`. -/
def fileText (env : TyEnv) (values : List Expr) (l : TextLayout := {}) : Expr :=
  let (l', parts) := splitLayout (env.writtenArgs l values)
  .call "String" ((l'.getD l).fileMark :: parts)

/-- The call that stands for one that writes the values `values`, when one of
them has no text: `print` reports it. -/
def unwritten (prog : Program) (env : TyEnv) (values : List Expr) : Option Expr :=
  let textless := values.any fun e => (inferExpr prog env .unknown e).2.any fun t => !printable prog t
  if textless then some (.call "print" values) else none

/-- The call `p.write(values)` on an open file. -/
def writeToFile (prog : Program) (env : TyEnv) (p : Place) (values : List Expr) : Expr :=
  (unwritten prog env values).getD (.method p (boundCallee "write") [fileText env values])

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
    if isFileHandle prog s && names.all (·.isNone) then some (writeToFile prog env p values) else none
  | "write_text", [none], [e] | "write_text", [some "value"], [e] =>
    if isLibraryPath prog s && (unwritten prog env [e]).isNone then
      some (.method p (boundCallee "write_text") [fileText env [e]]) else none
  | _, _, _ => none

/-- Whether the value `e` is a function, a method of a value included, or another name that needs no import. -/
def givesFunction (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match inferExpr prog env .unknown e, e with
  | (.funRef _, _), _ => true
  | (_, none), .place (.var x) => builtinName prog x
  | _, _ => false

/-- The calls that give what `print` writes to and whether it flushes it (`outputSource`), each with the place of the
argument that it stands for, where the arguments `values`, given by the names `names`, have it as `file`, or flush the
output of the program where that may be a file. `flush` is one of its own unless it is a literal. -/
def printOutput? (prog : Program) (env : TyEnv) (names : List (Option Name)) (values : List Expr) : Option (List (Nat × Expr)) := do
  let given (x : Name) := (names.zip values).findIdx? (·.1 == some x)
  let flush := (given "flush").bind (values[·]?)
  let flushes := flush.getD (.bool false)
  match given "file" with
  | some i =>
    let e ← values[i]?
    let views : Bool := match (inferExpr prog env .unknown e).2 with
      | some (.struct s) => (findStruct prog (heldStruct s)).any lendsDescriptor
      | some t => t == .unknown
      | none => true
    let known := flushes matches .bool _
    let apart := if known then [] else (given "flush").toList.map (·, .call "$printed" [flushes])
    if givesFunction prog env e then return (i, .call misraisedCall [typeOperand .unknown, typeOperand .unknown]) :: apart
    return (i, .call (if views then outputName else "$outputOf") [e, if known then flushes else .bool false]) :: apart
  | none =>
    guard (prog.structs.any (·.name == outputName) && flush.any (· != .bool false))
    return [(← given "flush", .call "$printed" [flushes])]

/-- The call of `print` with the arguments `values`, given by the names
`names`, when it says where the text goes or flushes a file (`printOutput?`). Each of these is an
argument of its own, evaluated in its place among the others. -/
def printToFile (prog : Program) (env : TyEnv) (names : List (Option Name)) (values : List Expr) :
    Option Expr := do
  let outputs ← printOutput? prog env names values
  let first := (outputs.head?.map (·.1)).getD 0
  let given := (names.zip values).zipIdx.filterMap fun ((n, e), i) =>
    if let some output := outputs.lookup i then some (some (if i == first then "file" else "flush"), output)
    else if n == some "flush" then none else some (n, e)
  if let some x := given.findSome? fun (n, _) => n.filter (!["sep", "end", "file", "flush"].contains ·) then
    return .call (misboundCallee (.unexpected x)) values
  -- Every other error comes before that of a `file` or a `flush` of another type.
  let (misfits, fitting) := given.partition fun (n, e) => (n == some "file" || n == some "flush") && misfit e
  let written := (fitting.filter (·.1.isNone)).map (·.2)
  let given := if !misfits.isEmpty && (unwritten prog env written).isSome then fitting else fitting ++ misfits
  let place (x : Name) := given.findIdx? (·.1 == some x)
  return .call "print" (env.writtenArgs { sep := place "sep", stop := place "end", output := place "file", flush := place "flush" } (given.map (·.2)))
where
  /-- Whether the call `e` of `printOutput?` is an error, since its argument has another type. -/
  misfit : Expr → Bool
    | .call "$printed" [e] => match (inferExpr prog env .bool e).2 with
      | some t => !(t == .bool || t == .num .bool || t == .unknown || (t.lanes?).any (·.lane == .bool))
      | none => false
    | .call f _ => f != outputName
    | _ => false

end MojoGrimoire.Parse
