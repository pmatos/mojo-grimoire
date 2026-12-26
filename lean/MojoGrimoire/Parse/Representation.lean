import MojoGrimoire.Check.Printable
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.Pack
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

/-- The name of the type of a value in its representation. -/
def reprHead (prog : Program) (t : Ty) : Option String := typeText (structText prog 64) 0 t

/-- What stands for a call of `repr` on a value whose type has no name here
(`structText`). -/
def unnamedRepr : Name := "$repr"

/-- The name that `repr` gives the type of a parameter `*xs`, whose elements have
the type that the argument of `packHeadCall` tells, or of `*a: *Ts`, whose name
and types its arguments tell (#1917). -/
def packHead (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  guard (f == packHeadCall)
  if let some (.str name, _) := args.get.head? then
    let texts := args.get.tail.map fun (_, t) => match t with
      | some (.array t _) => typeText (structText prog 64) 1 t
      | _ => none
    return if texts.all (·.isSome) then
        let s := s!"{name}[{", ".intercalate (texts.map (·.getD ""))}]"
        (.str s, some (.str s))
      else (.call unnamedRepr [], some .string)
  let some (.array t _) := args.get.head?.bind (·.2) | none
  match typeText (structText prog 64) 1 t with
  | some s => let s := s!"VariadicList[{s}]"; pure (.str s, some (.str s))
  | none => pure (.call unnamedRepr [], some .string)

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
def writeTexts (ps : List String) : List String := ps.map fun p => s!"w._writeOne(\"{p}\")"

/-- `repr` of a list, an array or another sequence, whose elements `x[i]`, or `x._entries[i]` with
`part`, are written as the text that no `String` is given twice, or of the `n` lanes of a vector,
which stand as `print` writes them. `head` stands before them and `last` after. -/
def reprRowSource (head : List String) (lanes : Option Nat) (last : List String) (part := "") : String :=
  let (n, element) := match lanes with
    | some n => (toString n, "w._writeOne(x[i])")
    | none => ("len(x)", s!"R0(x{part}[i], w)")
  let loop := [s!"for i in range({n}):", "    if i > 0:", "        w._writeOne(\", \")", "    " ++ element]
  reprBody (writeTexts head ++ (if lanes.isNone then "w._writeOpen()" :: loop ++ ["w._writeClose()"] else loop) ++ writeTexts last)

/-- `repr` of an optional value whose type is named `head`. -/
def reprOptionalSource (head : List String) : String :=
  reprBody (writeTexts (head ++ ["("]) ++ ["if x:", "    R0(x.value(), w)", "else:", "    w._writeOne(\"None\")"] ++ writeTexts [")"])

/-- `repr` of a dictionary or a set, in the order in which it keeps its entries, each written by the
statements `entry`. `head` stands before them. -/
def reprTableSource (head entry : List String) : String :=
  reprBody (writeTexts (head ++ ["(", "{"]) ++ ["for i in range(len(x._entries)):", "    var j = _tableAt(x._table, i)",
    "    if i > 0:", "        w._writeOne(\", \")"] ++ entry.map ("    " ++ ·) ++ writeTexts ["}", ")"])

/-- `repr` of a variant of `n` types: that of the value that it holds, in parentheses after
`head`. -/
def reprVariantSource (head : List String) (n : Nat) : String :=
  reprBody (writeTexts (head ++ ["("]) ++
    ((List.range n).flatMap fun k => [s!"if len(x._held{k}) != 0:", s!"    R{k}(x._held{k}[0], w)"]) ++ writeTexts [")"])

/-- `repr` of a counter: its pairs, the greatest count first, after `head`. -/
def reprCounterSource (head : List String) : String :=
  reprBody (["var ranks = x._ranked()"] ++ writeTexts (head ++ ["(", "{"]) ++
    ["for i in range(len(ranks)):", "    if i != 0:", "        w._writeOne(\", \")", "    R0(x._entries[ranks[i]].key, w)",
     "    w._writeOne(\": \")", "    w._repr(x._entries[ranks[i]].value)"] ++ writeTexts ["}", ")"])

/-- `repr` of a value of the type with cases `t`, named `head`, whose struct is
`sd`: the name of its case, and for a `union` the representations of what it holds in
parentheses (#1810). `R1` is that of the value in the field `A1`. -/
def reprCasesSource (head : String) (t : CaseType) (sd : StructDecl) : String :=
  let fields := (sd.fields.map (·.1)).zipIdx
  let text (c : Name) : List String :=
    let held := (fields.filter fun (f, _) => isFieldOfCase c f).zipIdx.flatMap fun ((_, k), i) =>
      (if i == 0 then [] else writeTexts [", "]) ++ [s!"R{k}(x.A{k}[0], w)"]
    writeTexts [head ++ "." ++ c] ++ (if t.union then writeTexts ["("] ++ held ++ writeTexts [")"] else [])
  reprBody (t.cases.zipIdx.flatMap fun ((c, _), k) => s!"if x.A0 == {k}:" :: (text c).map ("    " ++ ·))

/-- `repr` of a value written as `head`, then the `parts`, each with the pieces that
stand before it, and `last`. A part that is none cannot be written (`lacking`),
which `L` stands for, and an empty one is written by its pieces alone. -/
def reprPartsSource (head : List String) (parts : List (List String × Option String)) (last : List String) : String :=
  reprBody (writeTexts head ++ (parts.zipIdx.flatMap fun ((before, part), k) =>
    writeTexts ((if k == 0 then [] else [", "]) ++ before) ++
      if part == some "" then [] else [part.elim "L()" fun p => s!"R{k}(x{p}, w)"]) ++ writeTexts last)

/-- The pieces of the name `name` of the type `t`: the parts of a type
that has some stand apart, each of the types `parts` between two empty pieces. -/
def headPieces (prog : Program) (t : Ty) (name : String) : List String :=
  let named (u : Ty) : List String := (typeText (structText prog 64) 1 u).toList
  let applied (g : String) (inner : List String) : List String := g :: "[" :: inner ++ ["]"]
  let types (g : String) (ts : List Ty) := applied g ("" :: ((ts.map named).intersperse [", "]).flatten ++ [""])
  let sized (g : String) (u : Ty) (n : Nat) := applied g ("" :: named u ++ ["", ", ", "", toString n])
  match t with
  | .list u => types "List" [u]
  | .array u n => sized "Array" u n
  | .struct s =>
    let args := (appliedArguments prog s).getD []
    let held := args.filter (!isHashBuilder ·)
    match genericOf? s, args.map fun u => (u, typeNumber? u) with
    | some "StaticTuple", [(u, _), (_, some n)] => sized "StaticTuple" u n
    | some "IndexList", (_, some n) :: _ =>
      applied "IndexList" ["", toString n, ", ", ((indexType? s).elim (.int .int64) (·.2)).dtypeName]
    | some "BitSet", [(_, some n)] => applied "BitSet" ["", toString n]
    | some "Set", (u, _) :: _ =>
      applied "Set" ("" :: named u ++ ["", ", ", "Hasher", "=", "", builderText args (typeText (structText prog 64) 2), ""])
    | some g, _ =>
      let known := ["Optional", "Tuple", "Dict", "StringDict", "Deque", "LinkedList", "Counter", "Variant", sharedOwner, singleOwner]
      if known.contains g then types g held else [name]
    | none, _ => [name]
  | _ => [name]

/-- The text that writes `repr` of a value of the type `t`, and what its names stand
for beside `F` and `T`. -/
def reprWriterSource (prog : Program) (t : Ty) : Option (String × List (Name × Ty)) := do
  let name ← reprHead prog t
  let head := headPieces prog t name
  let parts (ts : List Ty) := ts.zipIdx.map fun (u, k) =>
    (s!"R{k}", Ty.struct (functionName reprWriter [closedText u]))
  let plain := reprBody ["w._repr(x)"]
  match t with
  | .list u | .array u _ => pure (reprRowSource (head ++ ["(", "["]) none ["]", ")"], parts [u])
  | .listIter (.struct "$text") (.view _) | .listIter (.struct "$text") (.held ..) => pure (reprBody ["w._repr(String(x))"], [])
  | .listIter u (.view .changing) | .listIter u (.view .reading) | .listIter u (.held ..) =>
    pure (reprRowSource (head ++ ["(", "["]) none ["]", ")"], parts [u])
  | .struct s =>
    if let some v := VectorTy.ofName? s then
      let head := ["SIMD[", "DType.", v.lane.dtypeName, ", ", "", toString v.length, "]("]
      return (reprRowSource head (some v.length) [")"], [])
    if t == errorTy prog then
      pure (reprBody (writeTexts ["Error", "("] ++ ["w._repr(String(x))"] ++ writeTexts [")"]), [])
    else if s == staticName then pure (reprBody ["w._repr(String(x))"], [])
    else if isOptionalName s then pure (reprOptionalSource head, parts (← appliedArguments prog s))
    else if let some ts := variantTypes? prog t then pure (reprVariantSource head ts.length, parts ts)
    else if isSequenceTy t then
      pure (reprRowSource (head ++ ["(", "["]) none ["]", ")"] "._entries", parts (← appliedArguments prog s))
    else if isCounterTy t then pure (reprCounterSource head, parts ((← appliedArguments prog s).take 1))
    else if isIndexListName s || isBitSetTy t then
      pure (reprBody (writeTexts (head ++ ["("]) ++ ["w._writeOne(x)"] ++ writeTexts [")"]), [])
    else if isStaticTupleName s then
      let [t, n] ← appliedArguments prog s | none
      let n ← typeNumber? n
      pure (reprPartsSource (head ++ ["(", ""]) ((List.range n).map fun k => ([], some s!"[{k}]")) ["", ")"],
        parts (List.replicate n t))
    else if isDictTy t then
      let args ← appliedArguments prog s
      pure (reprTableSource head ["R0(x._entries[j].key, w)", "w._writeOne(\": \")", "R1(x._entries[j].value, w)"],
        parts (if isKeywordDictTy t then .string :: args else args.take 2))
    else if isSetTy t then
      pure (reprTableSource head ["w._writeOpen()", "R0(x._entries[j], w)", "w._writeClose()"], parts ((← appliedArguments prog s).take 1))
    else if ownsValue s then
      pure (reprPartsSource (head ++ ["("]) [([], some "[]")] [")"], parts (← appliedArguments prog s))
    else if isTupleName s then
      let ts ← appliedArguments prog s
      let last := if ts.isEmpty then [] else "" :: if ts.length == 1 then [","] else []
      pure (reprPartsSource (head ++ ["(", ""]) ((List.range ts.length).map fun k => ([], some s!"[{k}]")) (last ++ [")"]),
        parts ts)
    else
      let sd ← findStruct prog s
      if writesItself prog sd "write_repr_to" then return (reprBody ["x.write_repr_to(w)"], [])
      if let some k := prog.cases.find? (·.name == s) then
        return (reprCasesSource (prog.shownName s) k sd, parts (sd.fields.map fun (f, u) => heldBy f u) ++
          sd.fields.zipIdx.map fun ((f, _), i) => (s!"A{i}", Ty.struct f))
      pure (reprPartsSource (head ++ ["("])
          (sd.fields.zipIdx.map fun ((f, u), k) => if u == .noneType then ([Name.shown f, "=", "None"], some "") else ([Name.shown f, "="], if printable prog u then some s!".A{k}" else none)) [")"],
        ("L", Ty.struct (lacking "Writable")) :: parts (sd.fields.map (·.2)) ++ sd.fields.zipIdx.map fun ((f, _), k) => (s!"A{k}", Ty.struct f))
  | _ => pure (plain, [])

/-- The text of `repr`, or of the function that writes what it gives (`reprWriter`), for a value of the
type `t`, and what its names stand for beside `F` and `T`. -/
def reprText (prog : Program) (t : Ty) (whole : Bool) : Option (String × List (Name × Ty)) :=
  if whole then some (reprSource, [("R0", .struct (functionName reprWriter [closedText t]))]) else reprWriterSource prog t

/-- The declaration of `repr`, or of the function that writes what it gives
(`reprWriter`), named `f`, for a value of the type `t`. -/
def reprDecl (prog : Program) (f : Name) (t : Ty) (whole : Bool) : Option FunDecl := do
  let (text, names) ← reprText prog t whole
  (← libraryText (("F", .struct f) :: ("T", t) :: names) text).funs.head?

/-- Whether every part of a value of the type `t` has a representation here:
the types in it have names (`reprHead`), `fuel` structs deep at most, but for
a field that cannot be written. -/
def representable (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, t => (reprHead prog t).isSome && match t with
    | .listIter (.struct "$text") _ => true
    | .list u | .array u _ | .listIter u (.view .changing) | .listIter u (.view .reading) | .listIter u (.held ..) => representable prog fuel u
    | .struct s =>
      if t == errorTy prog || isVectorName s then true
      else if isAppliedName s then ((appliedArguments prog s).getD []).all fun u => (typeNumber? u).isSome || representable prog fuel u
      else (findStruct prog s).any fun sd => writesItself prog sd "write_repr_to" ||
        sd.fields.all fun (_, u) => !printable prog u || representable prog fuel u
    | _ => true

end MojoGrimoire.Parse
