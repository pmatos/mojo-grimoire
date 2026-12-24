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

/-- The function that hashes the keys of a dictionary or the elements of a set,
as the name of their type inside another gives it. -/
def hashBuilderText : String :=
  "DefaultHashBuilder[std.hash._ahash.AHasher[[0, 0, 0, 0] : SIMD[DType.uint64, 4]]]"

/-- The name of the dictionaries or the sets `g`, declared in the module `m`,
of the types named `args`, `depth` types deep. Inside another type it says
where it is declared, from two types deep on, and how it hashes. The
name of a set always says the latter. -/
def tableText (depth : Nat) (m g : String) (args : List String) : String :=
  let hash := if depth ≥ 1 then ["std.hash.hasher." ++ hashBuilderText]
    else if g == "Set" then ["Hasher=" ++ hashBuilderText] else []
  s!"{namedInModule depth m g}[{", ".intercalate (args ++ hash)}]"

/-- The name of the struct `s`, `depth` types deep in that of another, `fuel`
applied types deep at most: that of an optional value names what it can hold,
and that of a tuple or a variant its types, which it does not say inside
another type. A `StaticString` is named as the view that it is. A struct with
parameters has the name that says them (`Program.shownName`), and deep in
another type a struct of the program names its file. -/
def structText (prog : Program) : Nat → Nat → Name → Option String
  | 0, _, _ => none
  | fuel + 1, depth, s =>
    if isVectorName s then some s else
    if isTupleName s && depth ≥ 1 then
      some (namedInModule depth "std.builtin.tuple" "Tuple" ++ "[<unprintable>, {}]")
    else if isVariantName s && depth ≥ 1 then
      some (namedInModule depth "std.utils.variant" "Variant" ++ "[<unprintable>, {}]")
    else if isBitSetTy (.struct s) then do
      let [n] ← appliedArguments prog s | none
      guard (depth == 0)
      pure s!"BitSet[{← typeNumber? n}]"
    else if isSequenceTy (.struct s) then do
      let [k] ← appliedArguments prog s | none
      guard (depth == 0)
      pure s!"{(genericOf? s).getD ""}[{← typeText (structText prog fuel) 1 k}]"
    else if isCounterTy (.struct s) then do
      let [k] ← appliedArguments prog s | none
      guard (depth == 0)
      pure s!"Counter[{← typeText (structText prog fuel) 1 k}]"
    else if isIndexListName s then do
      let [n] ← appliedArguments prog s | none
      let n ← typeNumber? n
      pure (if depth == 0 then s!"IndexList[{n}, int64]" else
        s!"{namedInModule depth "std.utils.index" "IndexList"}[{n} : SIMD[DType.int, 1], DType.int64]")
    else if isStaticTupleName s then do
      let [t, n] ← appliedArguments prog s | none
      let size := toString (← typeNumber? n) ++ if depth ≥ 1 then " : SIMD[DType.int, 1]" else ""
      pure s!"{namedInModule depth "std.utils.static_tuple" "StaticTuple"}[{← typeText (structText prog fuel) (depth + 1) t}, {size}]"
    else if isTupleName s || isOptionalName s || isVariantName s || ownsValue s then do
      let args ← (← appliedArguments prog s).mapM (typeText (structText prog fuel) (depth + 1))
      let g := if isTupleName s then "Tuple" else if isVariantName s then "Variant"
        else if isOptionalName s then namedInModule depth "std.collections.optional" "Optional"
        else if genericOf? s == some sharedOwner then namedInModule depth "std.memory.arc_pointer" sharedOwner
        else namedInModule depth "std.memory.owned_pointer" singleOwner
      pure s!"{g}[{", ".intercalate args}]"
    else if isKeywordDictTy (.struct s) then do
      let args ← (← appliedArguments prog s).mapM (typeText (structText prog fuel) (depth + 1))
      pure s!"{namedInModule depth "std.collections.dict" "StringDict"}[{", ".intercalate args}]"
    else if genericOf? s == some "Dict" || genericOf? s == some "Set" then do
      let args ← (← appliedArguments prog s).mapM (typeText (structText prog fuel) (depth + 1))
      let (m, g) := if genericOf? s == some "Set" then ("std.collections.set", "Set") else ("std.collections.dict", "Dict")
      pure (tableText depth m g args)
    else if s == staticName then
      some (namedInModule depth "std.collections.string.string_span" "StringSpan" ++ "[{}, {}]")
    else if s == codepointName then
      some (namedInModule depth "std.collections.string.codepoint" "Codepoint")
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

/-- The name that `repr` gives the type of a parameter `*xs`, whose elements have
the type that the argument of `packHeadCall` tells, or of `*a: *Ts`, whose name
and types its arguments tell (#1917). -/
def packHead (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  guard (f == packHeadCall)
  if let some (.str name, _) := args.get.head? then
    let texts := args.get.tail.map fun (_, t) => match t with
      | some (.array t _) => reprHead prog t
      | _ => none
    return if texts.all (·.isSome) then
        let s := s!"{name}[{", ".intercalate (texts.map (·.getD ""))}]"
        (.str s, some (.str s))
      else (.call unnamedRepr [], some .string)
  let some (.array t _) := args.get.head?.bind (·.2) | none
  match reprHead prog t with
  | some s => let s := s!"VariadicList[{s}]"; pure (.str s, some (.str s))
  | none => pure (.call unnamedRepr [], some .string)

/-- `repr` of a number, a `Bool` or a text. -/
def reprPlainSource : String := "
def F(x: T) -> String:
    return \"{!r}\".format(x)
"

/-- `repr` of a `StaticString` or a view of a text, by that of its text. -/
def reprStaticSource : String := "
def F(x: T) -> String:
    return R0(String(x))
"

/-- `repr` of an error, by that of its message. -/
def reprErrorSource : String := "
def F(x: T) -> String:
    return \"Error(\" + R0(String(x)) + \")\"
"

/-- `repr` of a list or an array whose type is named `head`. -/
def reprListSource (head : String) : String := s!"
def F(x: T) -> String:
    var w = String(\"{head}([\")
    for i in range(len(x)):
        if i > 0:
            w.write(\", \")
        w.write(R0(x[i]))
    w.write(\"])\")
    return w
"

/-- `repr` of a vector of `n` lanes whose type is named `head`. The lanes stand
as `print` writes them. -/
def reprVectorSource (head : String) (n : Nat) : String := s!"
def F(x: T) -> String:
    var w = String(\"{head}(\")
    for i in range({n}):
        if i > 0:
            w.write(\", \")
        w.write(x[i])
    w.write(\")\")
    return w
"

/-- `repr` of an optional value whose type is named `head`. -/
def reprOptionalSource (head : String) : String := s!"
def F(x: T) -> String:
    if x:
        return \"{head}(\" + R0(x.value()) + \")\"
    return \"{head}(None)\"
"

/-- `repr` of a dictionary or a set whose type is named `head`, in the order in
which it keeps its entries, each written as `entry`. -/
def reprTableSource (head entry : String) : String := s!"
def F(x: T) -> String:
    var w = String(\"{head}(\" + \"\{\")
    for i in range(len(x._entries)):
        var j = _tableAt(x._table, i)
        if i > 0:
            w.write(\", \")
        w.write({entry})
    w.write(\"})\")
    return w
"

/-- `repr` of a struct with a method of its own for it. -/
def reprOwnSource : String := "
def F(x: T) -> String:
    var w = String()
    x.write_repr_to(w)
    return w
"

/-- `repr` of a value written as `head`, then in parentheses the `parts`, each
with what stands before it, and `last`. -/
def reprPartsSource (head : String) (parts : List (String × String)) (last : String) : String :=
  let write (k : Nat) (before part : String) :=
    s!"    w.write(\"{if k == 0 then "" else ", "}{before}\", R{k}(x{part}))\n"
  s!"
def F(x: T) -> String:
    var w = String(\"{head}(\")
{String.join (parts.zipIdx.map fun ((before, part), k) => write k before part)}    w.write(\"{last})\")
    return w
"

/-- `repr` of a variant of `n` types, written as `head`: that of the value that
it holds, in parentheses. -/
def reprVariantSource (head : String) (n : Nat) : String :=
  s!"
def F(x: T) -> String:
    var w = String(\"{head}(\")
{String.join ((List.range n).map fun k =>
    s!"    if len(x._held{k}) != 0:\n        w.write(R{k}(x._held{k}[0]))\n")}    w.write(\")\")
    return w
"

/-- `repr` of a counter whose type is named `head`: its pairs, the greatest
count first. -/
def reprCounterSource (head : String) : String := s!"
def F(x: T) -> String:
    var ranks = x._ranked()
    var w = String(\"{head}(\" + \"{'{'}\")
    for i in range(len(ranks)):
        if i != 0:
            w.write(\", \")
        w.write(R0(x._entries[ranks[i]].key), \": Int(\", x._entries[ranks[i]].value, \")\")
    w.write(\"{'}'})\")
    return w
"

/-- `repr` of a value of the type with cases `t`, whose struct is `sd`: the
name of its case, and for a `union` the representations of what it holds in
parentheses (#1810). `R1` is that of the value in the field `A1`. -/
def reprCasesSource (t : CaseType) (sd : StructDecl) : String :=
  let fields := (sd.fields.map (·.1)).zipIdx
  let text (c : Name) : String :=
    let held := (fields.filter fun (f, _) => isFieldOfCase c f).map fun (_, k) => s!"R{k}(x.A{k}[0])"
    let start := t.name ++ "." ++ c
    if !t.union then s!"\"{start}\"" else
    s!"\"{start}(\"" ++ String.join (held.zipIdx.map fun (r, i) => (if i == 0 then " + " else " + \", \" + ") ++ r) ++ " + \")\""
  let branch (c : Name) (k : Nat) := s!"    if x.A0 == {k}:\n        return {text c}\n"
  s!"
def F(x: T) -> String:
{String.join (t.cases.zipIdx.map fun ((c, _), k) => branch c k)}    return \"\"
"

/-- The text of `repr` for a value of the type `t`, and what its names stand
for beside `F` and `T`. -/
def reprSource (prog : Program) (t : Ty) : Option (String × List (Name × Ty)) := do
  let head ← reprHead prog t
  let parts (ts : List Ty) := ts.zipIdx.map fun (u, k) =>
    (s!"R{k}", Ty.struct (functionName "repr" [Print.tyText u]))
  match t with
  | .list u | .array u _ => pure (reprListSource head, parts [u])
  | .listIter (.struct "$text") (.view _) => pure (reprStaticSource, parts [.string])
  | .struct s =>
    if let some v := VectorTy.ofName? s then return (reprVectorSource v.name v.length, [])
    if t == errorTy prog then pure (reprErrorSource, parts [.string])
    else if s == staticName then pure (reprStaticSource, parts [.string])
    else if isOptionalName s then pure (reprOptionalSource head, parts (← appliedArguments prog s))
    else if let some ts := variantTypes? prog t then
      pure (reprVariantSource head ts.length, parts ts)
    else if isSequenceTy t then
      pure ((reprListSource head).replace "x[" "x._entries[", parts (← appliedArguments prog s))
    else if isCounterTy t then pure (reprCounterSource head, parts (← appliedArguments prog s))
    else if isIndexListName s || isBitSetTy t then pure (s!"
def F(x: T) -> String:
    return \"{head}(\" + String(x) + \")\"
", [])
    else if isStaticTupleName s then
      let [t, n] ← appliedArguments prog s | none
      let n ← typeNumber? n
      pure (reprPartsSource head ((List.range n).map fun k => ("", s!"[{k}]")) "", parts (List.replicate n t))
    else if isDictTy t then
      let args ← appliedArguments prog s
      pure (reprTableSource head "R0(x._entries[j].key), \": \", R1(x._entries[j].value)",
        parts (if isKeywordDictTy t then .string :: args else args))
    else if genericOf? s == some "Set" then
      pure (reprTableSource head "R0(x._entries[j])", parts (← appliedArguments prog s))
    else if ownsValue s then
      pure (reprPartsSource head [("", "[]")] "", parts (← appliedArguments prog s))
    else if isTupleName s then
      let ts ← appliedArguments prog s
      pure (reprPartsSource head ((List.range ts.length).map fun k => ("", s!"[{k}]")) (if ts.length == 1 then "," else ""),
        parts ts)
    else
      let sd ← findStruct prog s
      if writesItself sd "write_repr_to" then return (reprOwnSource, [])
      if let some k := prog.cases.find? (·.name == s) then
        return (reprCasesSource k sd, parts (sd.fields.map fun (f, u) => heldBy f u) ++
          sd.fields.zipIdx.map fun ((f, _), i) => (s!"A{i}", Ty.struct f))
      pure (reprPartsSource head (sd.fields.zipIdx.map fun ((f, _), k) => (f ++ "=", s!".A{k}")) "",
        parts (sd.fields.map (·.2)) ++ sd.fields.zipIdx.map fun ((f, _), k) => (s!"A{k}", Ty.struct f))
  | _ => pure (reprPlainSource, [])

/-- The declaration of `repr`, named `f`, for a value of the type `t`. -/
def reprDecl (prog : Program) (f : Name) (t : Ty) : Option FunDecl := do
  let (text, names) ← reprSource prog t
  (← libraryText (("F", .struct f) :: ("T", t) :: names) text).funs.head?

/-- Whether every part of a value of the type `t` has a representation here:
the types in it have names (`reprHead`), `fuel` structs deep at most. -/
def representable (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, t => (reprHead prog t).isSome && match t with
    | .list u | .array u _ => representable prog fuel u
    | .struct s =>
      if t == errorTy prog || isVectorName s then true
      else if isAppliedName s then ((appliedArguments prog s).getD []).all fun u => (typeNumber? u).isSome || representable prog fuel u
      else (findStruct prog s).any fun sd => writesItself sd "write_repr_to" || sd.fields.all (representable prog fuel ·.2)
    | _ => true

end MojoGrimoire.Parse
