import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Core.Dict
import MojoGrimoire.Parse.CounterSource
import MojoGrimoire.Parse.DictSource
import MojoGrimoire.Parse.ErrorSource
import MojoGrimoire.Parse.SetSource
import MojoGrimoire.Parse.HashTypes
import MojoGrimoire.Parse.OptionalTypes

/-!
The declarations of the types of dictionaries and of their pairs (#1770),
from their text (`MojoGrimoire.Parse.dictSource`). A dictionary has the
methods that copy, compare or write its pairs only when its keys and values
can be copied, compared or written.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the type `t` can be that of the keys of a dictionary or of the
elements of a set. -/
def keyTy (prog : Program) (t : Ty) : Bool := hashable prog t && equatable prog t

/-- The struct of the pairs of a key of the type `k` and a value of the
type `v`, named `s`. -/
def entryDecl (prog : Program) (s : Name) (k v : Ty) : Option StructDecl := do
  let sd ← fromSource [("K", k), ("V", v), ("Entry", .struct s)] [] entrySource
  let copies := copyingOf prog k != .none && copyingOf prog v != .none
  pure { sd with copying := if copies then .explicit else .none
                 conformances := ownTraits prog [k, v] }

/-- The types that the declaration of a dictionary from `k` to `v` names. -/
def dictParts (k v : Ty) : List Name :=
  let entry := appliedName "DictEntry" [Print.tyText k, Print.tyText v]
  [hasherName, entry, optionalName (Print.tyText v), optionalName entry, appliedName "DictKeyError" [Print.tyText k], emptyDictName]

/-- The methods of `Dict` that may destroy a key or a value. A dictionary has none of them
when one of these cannot be destroyed (`unmetEntryMethod?`). -/
def destroyingDictMethods : List Name :=
  ["__setitem__", "setdefault", "pop", "clear", "update", "__or__", "__ior__"]

/-- The method `fd` of a dictionary, in the origin of whose result each subscript is one of a list. -/
def _root_.MojoGrimoire.Core.FunDecl.inLists (fd : FunDecl) : FunDecl :=
  let step (s : OriginStep) : OriginStep := if s matches .index then .element else s
  { fd with origin := fd.origin.map (·.map fun p => { p with steps := p.steps.map step }) }

/-- The struct of the dictionaries from `k` to `v`, named `s`. The error of a
missing key names the type of the keys `held`; it is an `Error` when `plain`. -/
def dictDecl (prog : Program) (s : Name) (k v : Ty) (held : String) (plain : Bool := false) : Option StructDecl := do
  let [_, entry, maybe, maybeEntry, missing, empty] := dictParts k v | none
  let σ := [("K", k), ("V", v), ("Pairs", .struct s), ("Entry", .struct entry),
    ("Maybe", .struct maybe), ("MaybeEntry", .struct maybeEntry),
    ("Hasher", .struct hasherName), ("Missing", if plain then errorType else .struct missing),
    ("Empty", .struct (if (prog.shown.lookup "EmptyDictError").isSome then "EmptyDictError" else empty))]
  let read := fromSource σ [("MISSING", if plain then s!"Error(\"DictKeyError[{held}]()\")" else "Missing()")]
  let copies := copyingOf prog k != .none && copyingOf prog v != .none
  let equal := copies && v != .noneType && equatable prog v
  let writes := printable prog k && printable prog v
  let dies := ![k, v].any (lacksBound prog · "Deinitable")
  let sd ← joined ((read dictSource).toList ++ (if copyingOf prog v != .none then (read lookedUpDictSource).toList else []) ++
    (if copies then (read copiedDictSource).toList else []) ++
    (if equal then (read equalDictSource).toList else []) ++
    (if writes then (read writtenDictSource).toList else []))
  let methods := sd.methods.map FunDecl.inLists
  pure { sd with
    copying := if copies then .explicit else .none
    methods := if dies then methods else
      methods.filter fun fd =>
        !(["$store", "$literal"] ++ destroyingDictMethods).contains fd.name
    statics := if dies then sd.statics else sd.statics.filter (· != "$literal")
    conformances := ownTraits prog [k, v] ++ ["Sized", "Iterable", "IterableOwned", "Boolable", "Defaultable"] ++
      (if equal then ["Equatable"] else []) ++ (if writes then ["Writable"] else []) ++
      (if copies && hashable prog v then ["Hashable"] else []) }

/-- The name of the type of a key of the type `k` or its count. -/
def heldCountName (k : Ty) : Name := appliedName "Variant" [Print.tyText k, "Int"]

/-- The types that the declaration of a counter of keys of the type `k` names. -/
def counterParts (k : Ty) : List Name := appliedName "CountTuple" [Print.tyText k] :: dictParts k .int

/-- The struct of a key of the type `k` with its count, named `s`. -/
def countedDecl (prog : Program) (s : Name) (k : Ty) : Option StructDecl := do
  let sd ← fromSource [("K", k), ("Counted", .struct s), ("Held", .struct (heldCountName k))] [] countedSource
  pure { sd with copying := if copyingOf prog k != .none then .explicit else .none
                 conformances := ["Movable", "Deinitable"] }

/-- The struct of the counters of keys of the type `k`, named `s`: that of the
dictionaries to `Int`, whose methods those of a counter replace. The keys
can always be copied. The error of a missing key names their type `held`. -/
def counterDecl (prog : Program) (s : Name) (k : Ty) (held : String) : Option StructDecl := do
  guard (copyingOf prog k != .none)
  let dict ← dictDecl prog s k .int held true
  let σ := [("K", k), ("Pairs", .struct s), ("Entry", .struct (appliedName "DictEntry" [Print.tyText k, "Int"])), ("Counted", .struct (appliedName "CountTuple" [Print.tyText k])),
    ("Maybe", .struct (optionalName "Int"))]
  let read := fromSource σ [("KEY", held)]
  let own ← joined ((read counterSource).toList ++ (if printable prog k then (read writtenCounterSource).toList else []))
  let kept := dict.methods.filter fun fd => !own.methods.any (·.name == fd.name)
  pure { dict with
    methods := kept ++ own.methods
    statics := dict.statics ++ own.statics
    conformances := dict.conformances.filter (· != "Hashable") }

/-- The struct, named `s`, whose static method makes the counter of `n` keys
of the type `k`, which it copies. -/
def counterLiteralDecl (s : Name) (k : Ty) (n : Nat) : Option StructDecl :=
  let names := (List.range n).map fun i => s!"e{i}"
  fromSource [("K", k), ("Pairs", .struct (appliedName "Counter" [Print.tyText k])), ("Literal", .struct s)]
    [("PARAMETERS", ", ".intercalate (names.map (· ++ ": K"))),
     ("BODY", String.join (names.map fun x => s!"        result._raise({x}, 1)\n"))] counterLiteralSource

/-- The methods of `Dict` that `StringDict` has too, beside those that no program
can name. -/
def keywordDictMethods : List Name :=
  ["__init__", "__setitem__", "__getitem__", "__contains__", "__len__", "pop", "popitem", "insert", "write_to"]

/-- The struct, named `s`, of the dictionaries that hold the arguments of the type
`v` given to a function's `**k` (#1917). -/
def keywordDictDecl (prog : Program) (s : Name) (v : Ty) : Option StructDecl := do
  let sd ← dictDecl prog s .string v "String"
  let _ :: entry :: maybe :: _ := dictParts .string v | none
  let read := fromSource [("K", .string), ("V", v), ("Pairs", .struct s), ("Entry", .struct entry), ("Maybe", .struct maybe)] []
  let own ← joined ((read keywordDictSource).toList ++ if copyingOf prog v != .none then (read foundKeywordSource).toList else [])
  let kept := sd.methods.filter fun fd => !["$hash", "$literal", "$sized"].contains fd.name &&
    (fd.name.startsWith "$" || keywordDictMethods.contains fd.name)
  pure { sd with methods := kept ++ own.methods, statics := []
                 conformances := sd.conformances.filter (!["Boolable", "Equatable", "Hashable"].contains ·) }

/-- The struct of the sets of elements of the type `t`, named `s`. The error of
a missing element names their type `held`. -/
def setDecl (prog : Program) (s : Name) (t : Ty) (held : String) : Option StructDecl := do
  let σ := [("K", t), ("Elements", Ty.struct s), ("Maybe", .struct (optionalName (Print.tyText t))),
    ("Hasher", .struct hasherName)]
  let read := fromSource σ [("KEY", held)]
  let dies := !lacksBound prog t "Deinitable"
  let copies := dies && copyingOf prog t != .none
  let writes := printable prog t
  let sd ← joined ((read setSource).toList ++ (if copies then (read copiedSetSource).toList else []) ++
    (if writes then (read writtenSetSource).toList else []))
  pure { sd with
    methods := if dies then sd.methods else sd.methods.filter fun fd => !["add", "clear"].contains fd.name
    copying := if copies then .explicit else .none
    conformances := ownTraits prog [t] ++ ["Sized", "Boolable", "Defaultable"] ++
      (if copies then ["Equatable", "Hashable"] else []) ++ if writes then ["Writable"] else [] }

/-- The struct, named `s`, whose static method looks for a value of the type
`t` in the elements of a `row`: those of a list or an array, or those of a
tuple that have that type. -/
def containsDecl (prog : Program) (s : Name) (row t : Ty) : Option StructDecl :=
  let test (i : String) := s!"            if row[{i}] == value:\n                return True\n"
  let body := match row with
    | .struct tuple =>
      let fields := ((findStruct prog tuple).map (·.fields)).getD []
      "        if True:\n            pass\n" ++ String.join ((fields.filter (·.2 == t)).map fun (k, _) => test k)
    | _ => "        for i in range(len(row)):\n" ++ test "i"
  fromSource [("K", t), ("Row", row), ("Lookup", .struct s)] [("BODY", body)] containsSource

/-- The struct, named `s`, whose static method makes the set of `n` elements
of the type `t`, which it copies. -/
def setLiteralDecl (s : Name) (t : Ty) (n : Nat) : Option StructDecl :=
  let names := (List.range n).map fun k => s!"e{k}"
  fromSource [("K", t), ("Elements", .struct (appliedName "Set" [Print.tyText t])), ("Literal", .struct s)]
    [("PARAMETERS", ", ".intercalate (names.map (· ++ ": K"))),
     ("BODY", String.join (names.map fun x => s!"        result.add({x}.copy())\n"))] setLiteralSource

/-- The types of the keys and of the values of the dictionaries of the type
`t`, if the program declares it. -/
def dictTypes? (prog : Program) (t : Ty) : Option (Ty × Ty) := do
  guard (isDictTy t)
  let .list (.struct entry) ← (findStruct prog (typeName t)).bind (·.fields.lookup entriesField) | none
  let sd ← findStruct prog entry
  pure (← sd.fields.lookup "key", ← sd.fields.lookup "value")

/-- The type of the keys of the counters of the type `t`, if the program
declares it. -/
def counterKey? (prog : Program) (t : Ty) : Option Ty := do
  guard (isCounterTy t)
  let .list (.struct entry) ← (findStruct prog (typeName t)).bind (·.fields.lookup entriesField) | none
  (← findStruct prog entry).fields.lookup "key"

end MojoGrimoire.Parse
