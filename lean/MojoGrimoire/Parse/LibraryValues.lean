import MojoGrimoire.Parse.InputSource
import MojoGrimoire.Comptime.HeldFunctions

/-!
Functions of the prelude, by their names (#934).

`var f = chr` makes a value as the name of a function of the program does. The program
then has a function that calls `chr`, and the name stands for that function. `abs` has a
type parameter, so it is a value only with one in brackets, `abs[Int]`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The functions of the prelude that are declared once and whose names are values, each with a function that
calls it. The other functions declared once have type parameters that their calls find, and their names are used
as `abs` is, but never with brackets. -/
def valueSources : List (Name × String) :=
  [("chr", "(c: Int) -> String:\n    return chr(c)\n"),
   ("ascii", "(value: StringSpan) -> String:\n    return ascii(value)\n"),
   ("atol", "(str_slice: StringSpan, base: Int = 10) raises -> Int:\n    return atol(str_slice, base)\n"),
   ("atof", "(str_slice: StringSpan) raises -> Float64:\n    return atof(str_slice)\n"),
   ("input", "(prompt: String = \"\") raises -> String:\n    return input(prompt)\n"),
   ("abs", "[T: Absable](value: T) -> T:\n    return abs(value)\n")] ++
  (bracketFunctions.filter (· != "abs")).map (·, "[T: AnyType](value: T):\n    pass\n")

/-- The name of the function that stands for the function `f` of the prelude where its name is a value. -/
def libraryValue (f : Name) : Name := s!"{f}__value"

/-- Whether `f` is the name of a function that stands for one of the prelude (`libraryValue`). -/
def isLibraryValue (f : Name) : Bool := f.endsWith (libraryValue "")

/-- The function `fd` with the names of the functions that stand for those of the prelude, `fs`, where no
variable of `fd` hides them. A name in the brackets of a call is one too. -/
def withLibraryNames (fs : List Name) (fd : FunDecl) : FunDecl :=
  let hidden := fd.params.map (·.name) ++ (Stmt.blockDeclared fd.body).map (·.1)
  let fs := fs.filter (!hidden.contains ·)
  let named (x : Name) := if fs.contains x then libraryValue x else x
  FunDecl.mapIn id (fun
    | .place (.var x) => .place (.var (named x))
    | .place (.index (.var x) i) => .place (.index (.var (named x)) i)
    | .call f es =>
      -- The target of `+=` is no value.
      let es := match es with
        | .place (.var y) :: rest => if augOps.any (·.1 == f) then .place (.var ((fs.find? (libraryValue · == y)).getD y)) :: rest else es
        | es => es
      match decodeInstance f with
      | some (g, args) => if args.any fs.contains then .call (instanceName g (args.map named)) es else .call f es
      | none => .call f es
    | e => e) fd

/-- The program and its functions, `declared`, as parsed from the tokens `toks`, with a function for each
function of the prelude that they name without a call (`valueSources`). -/
def withLibraryValues (toks : List Token) (declared : Program × List (Declared × List Nat)) :
    Program × List (Declared × List Nat) :=
  let (prog, bodies) := declared
  let fs := (valueSources.map (·.1)).filter fun f =>
    namesUncalled toks f (f == "abs") && (findFun prog f).isNone && (findStruct prog f).isNone
  if fs.isEmpty then declared else
  let source := "\n".intercalate (fs.filterMap fun f => (valueSources.lookup f).map fun s => s!"def {libraryValue f}{s}")
  match libraryText [] source with
  | some lib =>
    (withDeclarations (mapFuns prog (withLibraryNames fs)) lib,
      bodies.map fun (d, lines) => ({ d with decl := withLibraryNames fs d.decl }, lines))
  | none => declared

end MojoGrimoire.Parse
