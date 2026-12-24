import MojoGrimoire.Comptime.VectorTypes
import MojoGrimoire.Core.ParameterText
import MojoGrimoire.Parse.Representation

/-!
The name with which a struct with parameters writes itself (#1814).

`Writable`'s default and `repr` write such a struct with what its parameters
are: `Box[SIMD[DType.int, 1]](x=1)`. A type stands there as it does deep in the
name of another type, so a struct of the program says its file, `Box[main.P]`,
but for the outermost one. A value says its type (`numberParameter`), and a
value of a struct is its fields in braces.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The value `e` of the type `t` as the name of a struct of the program `prog`
writes it, `fuel` levels deep at most. A tuple holds its elements in one field.
A text ends in the character of code
zero and says how many bytes it has before that. -/
def valueText (prog : Program) : Nat → Ty → Expr → Option String
  | 0, _, _ => none
  | fuel + 1, t, e => match t, e with
    | .num k, .num x => numberParameter k x
    | .num (.int k), .int n => numberParameter (.int k) (.int (.ofInt k n))
    | .bool, .bool b => some (if b then "True" else "False")
    | .struct "DType", .place _ => (knownDType? e).map fun t => "DType." ++ t.dtypeName
    | .string, .str s => do
      let size ← numberParameter (.int .int) (.int (.ofInt .int s.utf8ByteSize))
      pure ("{\"" ++ s ++ "\x00\", " ++ size ++ "}")
    | .struct s, .call _ args | .struct s, .list _ args => do
      let types ← match tupleTypes? prog t, findStruct prog s with
        | some ts, _ => some ts
        | none, some sd => if isAppliedName s then none else some (sd.fields.map (·.2))
        | none, none => none
      let args := args.filter fun a => !(a matches .call "Made__" [])
      guard (args.length == types.length)
      let parts ← (types.zip args).mapM fun (u, a) => valueText prog fuel u a
      let fields := "{" ++ ", ".intercalate parts ++ "}"
      pure (if isTupleName s then "{" ++ fields ++ "}" else fields)
    | _, _ => none

/-- The type `t` as inference holds it, which a program writes as the
application of a generic type of the library, and the program `prog` with the
types of tuples and optional values that it names declared. -/
def withLibraryTypes (prog : Program) (t : Ty) : Program × Ty :=
  let t := Ty.withTuples prog (Ty.bindBuiltin prog t)
  (((Ty.structNames t).filter isAppliedName).foldl (declareTuple 64) prog, t)

/-- Whether the type `t` is one of tuples or of optional values that is
`RegisterPassable`, as it is when each type it holds is; `fuel` bounds how
deep the types nest. -/
def passesInRegisters : Nat → Program → Ty → Bool
  | fuel + 1, prog, .struct s => (isTupleName s || isOptionalName s) &&
    (appliedArguments prog s).any (·.all fun u =>
      let (prog, u) := withLibraryTypes prog u
      conformsTo prog u "RegisterPassable" || passesInRegisters fuel prog u)
  | _, _, _ => false

/-- Whether a value of the type `t` meets the bound `k` in the program `prog`
(`conformsTo`, `passesInRegisters`). -/
def meetsBound (prog : Program) (t : Ty) (k : Name) : Bool :=
  let (prog, t) := withLibraryTypes prog t
  conformsTo prog t k || (k == "RegisterPassable" && passesInRegisters 64 prog t)

/-- The names of the prelude's types that are structs without parameters here,
deep in the name of another type. -/
def libraryTypeText (prog : Program) (t : Ty) : Option String :=
  match t with
  | .noneType => some "std.builtin.none.NoneType"
  | .struct s =>
    if (findStruct prog s).isSome then none else
    [("NoneType", "std.builtin.none.NoneType"), ("Error", "std.builtin.error.Error")].lookup s
  | _ => none

/-- The name of the struct `s` with the parameters `params` as it writes itself,
in the program `prog` that holds the structs these name; none for one that has a
parameter with no text here. -/
def printedName (prog : Program) (s : Name) (params : List (Name × Meaning)) : Option String := do
  let texts ← params.mapM fun (_, m) => match m with
    | .type t =>
      let (prog, t) := withLibraryTypes prog t
      libraryTypeText prog t <|> typeText (structText prog 64) 2 t
    | .value e t =>
      let (prog, t) := withLibraryTypes prog t
      valueText prog 64 t e
    | _ => none
  pure s!"{writtenName prog.mark s}[{", ".intercalate texts}]"

/-- Whether the struct `sd` writes itself with its name, by `Writable`'s
default, and that has no text here. -/
def writesNoName (prog : Program) (sd : StructDecl) : Bool :=
  prog.shownName sd.name == "" && conformsTo prog (.struct sd.name) "Writable" &&
    !sd.methods.any (·.name == "write_to")

end MojoGrimoire.Comptime
