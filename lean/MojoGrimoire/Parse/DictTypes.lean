import MojoGrimoire.Check.HeldBounds
import MojoGrimoire.Check.OwnedEnds
import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Core.Dict
import MojoGrimoire.Parse.CounterSource
import MojoGrimoire.Parse.DictSource
import MojoGrimoire.Parse.ErrorSource
import MojoGrimoire.Parse.SetSource
import MojoGrimoire.Parse.HashTypes
import MojoGrimoire.Parse.HeldSource
import MojoGrimoire.Parse.OptionalTypes
import MojoGrimoire.Parse.TupleSearch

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

/-- Whether a literal of a dictionary or a set can hold values of the type `t`: it copies
them, and destroys its own. -/
def literalEntry (prog : Program) (t : Ty) : Bool :=
  copyingOf prog t != .none && !lacksBound prog t "Deinitable"

/-- The name among those that write themselves (`Program.shown`) that says that the text of the program has the
name `deinit_with`. -/
def endsNamed : Name := "$deinit_with"

/-- Whether the text of the program has the name `deinit_with`. Without it, no dictionary and no set needs that
method, whose text would take time to read. -/
def _root_.MojoGrimoire.Core.Program.namesEnds (prog : Program) : Bool := (prog.shown.lookup endsNamed).isSome

/-- The struct of the pairs of a key of the type `k` and a value of the
type `v`, named `s`. -/
def entryDecl (prog : Program) (s : Name) (k v : Ty) : Option StructDecl := do
  let read := holdingSource prog s [("K", k), ("V", v), ("Entry", holderTy s)] []
  let sd ← joined ((read entrySource).toList ++ if prog.namesEnds then (read endedEntrySource).toList else [])
  let copies := copyingOf prog k != .none && copyingOf prog v != .none
  -- No constant holds a view, so a pair of views is never made from its fields.
  let methods := callableEnds v (if (slotsOf s).isEmpty then sd.methods else sd.methods.filter (·.name != "$whole"))
  pure { sd with copying := if copies then .explicit else .none
                 conformances := ownTraits prog [k, v], methods }

/-- The types that the declaration of a dictionary from `k` to `v` names, with the origins that `k` and `v` name. -/
def dictParts (k v : Ty) : List Name :=
  let entry := holdingTy (appliedName "DictEntry") [k, v]
  let named : Ty → Name
    | .struct s => s
    | t => typeName t
  [hasherName, named entry, named (optionalOf v), named (optionalOf entry),
   named (holdingTy (appliedName "DictKeyError") [k]), emptyDictName]

/-- The method `fd` of a dictionary, in the origin of whose result each subscript is one of a list. -/
def _root_.MojoGrimoire.Core.FunDecl.inLists (fd : FunDecl) : FunDecl :=
  let step (s : OriginStep) : OriginStep := if s matches .index | .indexBy _ then .element else s
  { fd with origin := fd.origin.map (·.map fun p => { p with steps := p.steps.map step }) }

/-- The struct of the dictionaries from `k` to `v`, named `s`. The error of a
missing key names the type of the keys `held`; it is an `Error` when `plain`. -/
def dictDecl (prog : Program) (s : Name) (k v : Ty) (held : String) (plain : Bool := false) : Option StructDecl := do
  let [_, entry, maybe, maybeEntry, missing, empty] := dictParts k v | none
  let σ := [("K", k), ("V", v), ("Pairs", holderTy s), ("Entry", .struct entry),
    ("Maybe", .struct maybe), ("MaybeEntry", .struct maybeEntry),
    ("Hasher", .struct hasherName), ("Missing", if plain then errorType else .struct missing),
    ("Empty", .struct (if (prog.shown.lookup "EmptyDictError").isSome then "EmptyDictError" else empty))]
  let read := holdingSource prog s σ [("MISSING", if plain then s!"Error(\"DictKeyError[{held}]()\")" else "Missing()")]
  let copies := copyingOf prog k != .none && copyingOf prog v != .none
  let equal := copies && v != .noneType && heldEquatable prog v
  let writes := heldPrintable prog k && heldPrintable prog v
  let dies := ![k, v].any (lacksBound prog · "Deinitable")
  let sd ← joined ((read dictSource).toList ++ (if copyingOf prog v != .none then (read lookedUpDictSource).toList else []) ++
    (if copies then (read copiedDictSource).toList else []) ++
    (if equal then (read equalDictSource).toList else []) ++
    (if writes then (read writtenDictSource).toList else []) ++
    (if prog.namesEnds then (read endedDictSource).toList else []))
  -- No function converts to a type with a `ref` parameter, so a literal of such values has none (#934).
  let methods := (callableEnds v sd.methods).map fun fd => if fd.name == "$literal" && v matches .fn .. && !Check.validTy prog v
    then { fd with body := [.ret (some (.call s []))] } else fd.inLists
  pure { sd with
    copying := if copies then .explicit else .none
    methods := if dies then methods else
      methods.filter fun fd =>
        !(["$store", "$literal"] ++ destroyingDictMethods).contains fd.name ||
          fd.name == "pop" && fd.params.length == 2 && !lacksBound prog k "Deinitable"
    statics := if dies then sd.statics else sd.statics.filter (· != "$literal")
    conformances := ownTraits prog [k, v] ++ ["Sized", "Iterable", "IterableOwned", "Boolable", "Defaultable"] ++
      (if equal then ["Equatable"] else []) ++ (if writes then ["Writable"] else []) ++
      (if heldHashable prog v then ["Hashable"] else []) }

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
  let own ← joined ((read counterSource).toList ++ (if heldPrintable prog k then (read writtenCounterSource).toList else []))
  let kept := dict.methods.filter fun fd =>
    !own.methods.any (·.name == fd.name) && fd.name != "deinit_with" && !fd.name.startsWith readEndMethod
  pure { dict with
    -- One that cannot be destroyed is no result of an operator.
    methods := (kept ++ own.methods).filter fun fd => !(isBareKey (typeName k) && countingOperators.contains fd.name)
    statics := dict.statics ++ own.statics
    conformances := (dict.conformances.filter (· != "Hashable")).map fun c =>
      if c == "Deinitable" && isBareKey (typeName k) then "not Deinitable" else c }

/-- The struct, named `s`, whose static method makes the counter of `n` keys
of the type `k`, which it copies, with the hasher of `builder`. -/
def counterLiteralDecl (s : Name) (k : Ty) (n : Nat) (builder : List Ty := []) : Option StructDecl :=
  let names := (List.range n).map fun i => s!"e{i}"
  fromSource [("K", k), ("Pairs", .struct (appliedName "Counter" (Print.tyText k :: builder.map Print.tyText))), ("Literal", .struct s)]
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
  pure { sd with methods := kept ++ own.methods, statics := sd.statics.filter (·.startsWith "$")
                 conformances := sd.conformances.filter (!["Boolable", "Equatable", "Hashable"].contains ·) }

/-- The struct of the sets of elements of the type `t`, named `s`. The error of
a missing element names their type `held`. Those of a type that is left open, as in `def f(s: Set)`,
are not known to be copied (`isOpenedName`), so such a set has no operators and no hash. -/
def setDecl (prog : Program) (s : Name) (t : Ty) (held : String) : Option StructDecl := do
  let σ := [("K", t), ("Elements", holderTy s), ("Maybe", optionalOf t),
    ("Hasher", .struct hasherName)]
  let read := holdingSource prog s σ [("KEY", held)]
  let dies := !lacksBound prog t "Deinitable"
  let copies := copyingOf prog t != .none && !(match t with | .struct x => isOpenedName x | _ => false)
  let writes := heldPrintable prog t
  let sd ← joined ((read setSource).toList ++ (if copies then (read copiedSetSource).toList else []) ++
    (if writes then (read writtenSetSource).toList else []) ++
    (if prog.namesEnds then (read endedSetSource).toList else []))
  pure { sd with
    methods := if dies then sd.methods else
      -- `union` is a word of the language, so the name of the method stands in backticks.
      sd.methods.filter fun fd => !("$chosen" :: "$from" :: "`union`" :: destroyingSetMethods).contains fd.name
    statics := if dies then sd.statics else sd.statics.filter (· != "$from")
    copying := if copies then .explicit else .none
    conformances := ownTraits prog [t] ++ ["Sized", "Iterable", "IterableOwned", "Boolable", "Defaultable"] ++
      (if copies then ["Equatable", "Comparable", "Hashable"] else []) ++ if writes then ["Writable"] else [] }

/-- The table `sd`, whose keys have the type `k`, with the hash that `builder` gives them, and
with that of its `pairs` if they have one. -/
def hashedBy (prog : Program) (k builder : Ty) (pairs : Bool) (sd : StructDecl) : Option StructDecl := do
  let hasher ← hasherOf? builder
  let σ := [("K", k), ("Table", holderTy sd.name), ("Own", hasher), ("HashOf", .struct (ownHashName (hashedTy k) hasher))]
  let own ← holdingSource prog sd.name σ [] ownTableSource
  let pair := if pairs then ((holdingSource prog sd.name σ [] ownPairSource).map (·.methods)).getD [] else []
  pure { sd with methods := sd.methods.filter (·.name != "$hash") ++ own.methods ++ pair }

/-- The struct, named `s`, whose static method looks for a value of the type
`t` in the elements of a `row`: those of a list or an array, or those of a
tuple that have that type, whatever a view shows. -/
def containsDecl (prog : Program) (s : Name) (row t : Ty) : Option StructDecl :=
  let test (i : String) := s!"            if row[{i}] == value:\n                return True\n"
  let body := match row with
    | .struct _ =>
      let fields := ((tupleTypes? prog row).getD []).zipIdx
      "        if True:\n            pass\n" ++ String.join ((fields.filter (searchedAlike ·.1 t)).map fun (_, k) => test (toString k))
    | _ => "        for i in range(len(row)):\n" ++ test "i"
  holdingSource prog s [("K", t), ("Row", row), ("Lookup", holderTy s)] [("BODY", body)] containsSource

/-- The struct, named `s`, whose static method makes the set of `n` elements
of the type `t`, which it copies, with the hasher of `builder`. -/
def setLiteralDecl (prog : Program) (s : Name) (t : Ty) (n : Nat) (builder : List Ty := []) : Option StructDecl :=
  let names := (List.range n).map fun k => s!"e{k}"
  holdingSource prog s [("K", t), ("Elements", holdingTy (appliedName "Set") (t :: builder)), ("Literal", holderTy s)]
    [("PARAMETERS", ", ".intercalate (names.map (· ++ ": K"))),
     ("BODY", String.join (names.map fun x => s!"        result.add({x}.copy())\n"))] setLiteralSource

/-- The types of the keys and of the values of the dictionaries of the type
`t`, if the program declares it. -/
def dictTypes? (prog : Program) (t : Ty) : Option (Ty × Ty) := do
  guard (isDictTy t)
  let .struct s := t | none
  let .list (.struct entry) ← (findStruct prog s).bind (·.fields.lookup entriesField) | none
  let sd ← findStruct prog entry
  -- The pairs name the origins as the dictionary's own type does, and that says what these are.
  let part := fun f => (sd.fields.lookup f).map fun u => openedTy s (openedTy entry u)
  pure (← part "key", ← part "value")

/-- The type of the keys of the counters of the type `t`, if the program
declares it. -/
def counterKey? (prog : Program) (t : Ty) : Option Ty := do
  guard (isCounterTy t)
  let .list (.struct entry) ← (findStruct prog (typeName t)).bind (·.fields.lookup entriesField) | none
  (← findStruct prog entry).fields.lookup "key"

/-- The type of the elements of the sets of the type `t`, if the program
declares it. -/
def setType? (prog : Program) (t : Ty) : Option Ty := do
  let .struct s := t | none
  guard (isSetTy t)
  let .list u ← (findStruct prog s).bind (·.fields.lookup entriesField) | none
  pure (openedTy s u)

end MojoGrimoire.Parse
