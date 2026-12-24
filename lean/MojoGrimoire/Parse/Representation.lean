import MojoGrimoire.Check.Printable
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.TypeText
import MojoGrimoire.Core.Vector
import MojoGrimoire.Parse.Library
import MojoGrimoire.Parse.TupleTypes

/-!
The text of `repr` (#1824), in the language itself.

`repr(x)` writes a value so that it shows its type: `Int(1)`, `'a'`. Each type
has a function of its own, which calls those of the parts of the value. In a
text `R0`, `R1` and so on stand for these, and `A0`, `A1` for the names of the
fields.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name of the struct `s`, `depth` types deep in that of another, `fuel`
applied types deep at most: that of an optional value names what it can hold,
and that of a tuple the types of its elements, which it does not say inside
another type. A `StaticString` is named as the view that it is. A struct with
parameters has the name that says them (`Program.shownName`), and deep in
another type a struct of the program names its file. -/
def structText (prog : Program) : Nat → Nat → Name → Option String
  | 0, _, _ => none
  | fuel + 1, depth, s =>
    if isVectorName s then some s else
    if isTupleName s && depth ≥ 1 then
      some (namedInModule depth "std.builtin.tuple" "Tuple" ++ "[<unprintable>, {}]")
    else if isTupleName s || isOptionalName s then do
      let args ← (← appliedArguments prog s).mapM (typeText (structText prog fuel) (depth + 1))
      let g := if isTupleName s then "Tuple" else namedInModule depth "std.collections.optional" "Optional"
      pure s!"{g}[{", ".intercalate args}]"
    else if s == staticName then
      some (namedInModule depth "std.collections.string.string_span" "StringSpan" ++ "[{}, {}]")
    else do
      guard (depth ≤ 1 || (findStruct prog s).isSome)
      let name := prog.shownName s
      guard (name != "")
      pure (namedInModule depth (prog.moduleOf s) name)

/-- The name of the type of a value in its representation. -/
def reprHead (prog : Program) (t : Ty) : Option String := typeText (structText prog 64) 0 t

/-- What stands for a call of `repr` on a value whose type has no name here
(`structText`). -/
def unnamedRepr : Name := "$repr"

/-- `repr`, by the function `R0` that writes what it gives. -/
def reprSource : String := "
def F(x: T) -> String:
    var w = String()
    R0(x, w)
    return w
"

/-- The text of a function that writes `repr` of `x` to `w` with the statements
`body`. -/
def reprBody (body : List String) : String :=
  "\ndef F(x: T, mut w: Some[Writer]):\n" ++ String.join (body.map ("    " ++ · ++ "\n"))

/-- The statements that write the pieces `ps` of a text to `w`. -/
def writeTexts (ps : List String) : List String := ps.map fun p => s!"w._write(\"{p}\")"

/-- `repr` of a list or an array, whose elements are written as the text that
no `String` is given twice, or of the `n` lanes of a vector, which stand as `print` writes them.
`head` stands before them and `last` after. -/
def reprRowSource (head : List String) (lanes : Option Nat) (last : List String) : String :=
  let (n, element) := match lanes with
    | some n => (toString n, "w._write(x[i])")
    | none => ("len(x)", "R0(x[i], w)")
  let loop := [s!"for i in range({n}):", "    if i > 0:", "        w._write(\", \")", "    " ++ element]
  reprBody (writeTexts head ++ (if lanes.isNone then "w._open()" :: loop ++ ["w._close()"] else loop) ++ writeTexts last)

/-- `repr` of an optional value whose type is named `head`. -/
def reprOptionalSource (head : List String) : String :=
  reprBody (writeTexts (head ++ ["("]) ++ ["if x:", "    R0(x.value(), w)", "else:", "    w._write(\"None\")"] ++ writeTexts [")"])

/-- `repr` of a value written as `head`, then the `parts`, each with the pieces that
stand before it, and `last`. A part that is none cannot be written (`lacking`),
which `L` stands for. -/
def reprPartsSource (head : List String) (parts : List (List String × Option String)) (last : List String) : String :=
  reprBody (writeTexts head ++ (parts.zipIdx.flatMap fun ((before, part), k) =>
    writeTexts ((if k == 0 then [] else [", "]) ++ before) ++ [part.elim "L()" fun p => s!"R{k}(x{p}, w)"]) ++ writeTexts last)

/-- The pieces of the name `name` of the type `t`: the parts of a type
that has some stand apart, each of the types `parts` between two empty pieces. -/
def headPieces (prog : Program) (t : Ty) (name : String) : List String :=
  let named (u : Ty) : List String := (typeText (structText prog 64) 1 u).toList
  let applied (g : String) (inner : List String) : List String := g :: "[" :: inner ++ ["]"]
  match t with
  | .list u => applied "List" ("" :: named u ++ [""])
  | .array u n => applied "Array" ("" :: named u ++ ["", ", ", "", toString n])
  | .struct s =>
    let args := ((appliedArguments prog s).getD []).map named
    if isOptionalName s then applied "Optional" ("" :: args.flatten ++ [""])
    else if isTupleName s then applied "Tuple" ("" :: (args.intersperse [", "]).flatten ++ [""])
    else [name]
  | _ => [name]

/-- The text that writes `repr` of a value of the type `t`, and what its names stand
for beside `F` and `T`. -/
def reprWriterSource (prog : Program) (t : Ty) : Option (String × List (Name × Ty)) := do
  guard !(isDictTy t)
  let name ← reprHead prog t
  let head := headPieces prog t name
  let parts (ts : List Ty) := ts.zipIdx.map fun (u, k) =>
    (s!"R{k}", Ty.struct (functionName reprWriter [Print.tyText u]))
  let plain := reprBody ["w._repr(x)"]
  match t with
  | .list u | .array u _ => pure (reprRowSource (head ++ ["(", "["]) none ["]", ")"], parts [u])
  | .struct s =>
    if let some v := VectorTy.ofName? s then
      let head := ["SIMD[", "DType.", v.lane.dtypeName, ", ", "", toString v.length, "]("]
      return (reprRowSource head (some v.length) [")"], [])
    if t == errorTy prog then
      pure (reprBody (writeTexts ["Error", "("] ++ ["w._repr(String(x))"] ++ writeTexts [")"]), [])
    else if s == staticName then pure (reprBody ["w._repr(String(x))"], [])
    else if isOptionalName s then pure (reprOptionalSource head, parts (← appliedArguments prog s))
    else if isTupleName s then
      let ts ← appliedArguments prog s
      let last := if ts.isEmpty then [] else "" :: if ts.length == 1 then [","] else []
      pure (reprPartsSource (head ++ ["(", ""]) ((List.range ts.length).map fun k => ([], some s!"[{k}]")) (last ++ [")"]),
        parts ts)
    else
      let sd ← findStruct prog s
      if writesItself prog sd "write_repr_to" then return (reprBody ["x.write_repr_to(w)"], [])
      pure (reprPartsSource (head ++ ["("])
          (sd.fields.zipIdx.map fun ((f, u), k) => ([f, "="], if printable prog u then some s!".A{k}" else none)) [")"],
        ("L", Ty.struct (lacking "Writable")) :: parts (sd.fields.map (·.2)) ++ sd.fields.zipIdx.map fun ((f, _), k) => (s!"A{k}", Ty.struct f))
  | _ => pure (plain, [])

/-- The declaration of `repr`, or of the function that writes what it gives
(`reprWriter`), named `f`, for a value of the type `t`. -/
def reprDecl (prog : Program) (f : Name) (t : Ty) (whole : Bool) : Option FunDecl := do
  let (text, names) ← if whole then some (reprSource, [("R0", Ty.struct (functionName reprWriter [Print.tyText t]))])
    else reprWriterSource prog t
  (← libraryText (("F", .struct f) :: ("T", t) :: names) text).funs.head?

/-- Whether every part of a value of the type `t` has a representation here:
the types in it have names (`reprHead`), `fuel` structs deep at most, but for
a field that cannot be written. -/
def representable (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, t => (reprHead prog t).isSome && match t with
    | .list u | .array u _ => representable prog fuel u
    | .struct s =>
      if isDictTy t then false
      else if t == errorTy prog || isVectorName s then true
      else if isAppliedName s then ((appliedArguments prog s).getD []).all (representable prog fuel)
      else (findStruct prog s).any fun sd => writesItself prog sd "write_repr_to" ||
        sd.fields.all fun (_, u) => !printable prog u || representable prog fuel u
    | _ => true

end MojoGrimoire.Parse
