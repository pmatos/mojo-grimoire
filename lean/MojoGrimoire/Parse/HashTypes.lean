import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.StaticTuple
import MojoGrimoire.Parse.Library

/-!
The types that give the hash of a value (#1770), declared by their text.

`Hasher[]` is the library's hasher, `DefaultHasher`, and `SomeHasher[]` the type
of a parameter that takes any. `Hasher[T]` holds two
functions for the values of the type `T`: the hash of one by itself, and
what takes one into a hasher. No program can write either name.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A hasher: the state of a hash that has taken some parts of a value. -/
def hasherSource : String := "
struct Hasher:
    var _state: Int

    def __init__(out self):
        self._state = _hashStart()

    def finish(self) -> UInt64:
        return UInt64(_hashDone(self._state))
"

/-- What `hash(x)` calls for a value of the type `K`, and what takes a value
of a type of the standard library that has parts into a hasher, whose
statements replace `BODY`. -/
def hashSource : String := "
struct HashOf:
    @staticmethod
    def _of(value: K) -> UInt64:
        var hasher = Hasher()
        hasher._update(value)
        return UInt64(_hashDone(hasher._state))

    @staticmethod
    def _into(mut hasher: AnyHasher, value: K):
BODY"

/-- What gives the hash of a value of the type `K` by a hasher of the type `Own`, as
the keys of a table that names it have theirs (#2056). -/
def ownHashSource : String := "
struct HashOf:
    @staticmethod
    def _of(value: K) -> UInt64:
        var hasher = Own()
        value.__hash__(hasher)
        return hasher.finish()
"

/-- What a table has whose keys are hashed so. -/
def ownTableSource : String := "
struct Table:
    def _hash(self, key: K) -> Int:
        return Int(HashOf._of(key))
"

/-- What a dictionary has with such keys whose values have a hash too: that of the pair
at `j`. -/
def ownPairSource : String := "
struct Table:
    def _pair(self, j: Int) -> UInt64:
        var hasher = Own()
        self._entries[j].key.__hash__(hasher)
        self._entries[j].value.__hash__(hasher)
        return hasher.finish()
"

/-- The type `DefaultHashBuilder[Own]`. -/
def hashBuilderSource : String := "
struct Builder:
    def __init__(out self):
        pass

    def build_hasher(self) -> Own:
        return Own()
"

/-- The hasher that the argument `t` in the name of a type stands for: the library's has the
name there by which a program imports it. -/
def namedHasher (t : Ty) : Ty := if t == .struct defaultHasher then .struct hasherName else t

/-- The struct, named `s`, that gives the hash of a value of the type `t` by a hasher
of the type `own`. -/
def ownHashDecl (s : Name) (t own : Ty) : Option StructDecl :=
  fromSource [("K", t), ("HashOf", .struct s), ("Own", namedHasher own)] [] ownHashSource

/-- The struct, named `s`, of what makes hashers of the type `own`. -/
def hashBuilderDecl (s : Name) (own : Ty) : Option StructDecl := do
  let sd ← fromSource [("Builder", .struct s), ("Own", namedHasher own)] [] hashBuilderSource
  pure { sd with copying := .implicit, conformances := ["Defaultable", "HasherBuilder", "ImplicitlyCopyable", "Copyable", "Movable", "Deinitable"] }

/-- The name of the type that gives the hash of a value of the type `t` by a hasher of the type `own`. -/
def ownHashName (t own : Ty) : Name := appliedName "Hasher" [Print.tyText t, Print.tyText own]

/-- The type of the hashers that the type `builder` makes, which is a struct. -/
def hasherOf? (builder : Ty) : Option Ty := do
  let .struct s := builder | none
  guard (isHashBuilder builder)
  pure (namedHasher (.struct ((s.drop (hashBuilder.length + 1)).dropEnd 1).toString))

/-- The table `sd`, whose keys have the type `k`, with the hash that `builder` gives them, and
with that of its `pairs` if they have one. -/
def hashedBy (k builder : Ty) (pairs : Bool) (sd : StructDecl) : Option StructDecl := do
  let hasher ← hasherOf? builder
  let σ := [("K", k), ("Table", .struct sd.name), ("Own", hasher), ("HashOf", .struct (ownHashName k hasher))]
  let own ← fromSource σ [] ownTableSource
  let pair := if pairs then ((fromSource σ [] ownPairSource).map (·.methods)).getD [] else []
  pure { sd with methods := sd.methods.filter (·.name != "$hash") ++ own.methods ++ pair }

/-- The struct of the hashers. -/
def hasherDecl : Option StructDecl := do
  let sd ← fromSource [("Hasher", .struct hasherName)] [] hasherSource
  pure { sd with conformances := ["Defaultable", "Hasher", "Movable", "Deinitable"] }

/-- The declaration of the type of the parameters that take any hasher: a type of
which a program knows only that it conforms to `Hasher` (#2056). What takes a value
into it is a call of its own (`MojoGrimoire.Parse.hashingCall`). -/
def anyHasher : StructDecl :=
  { name := anyHasherName, fields := [], fieldwiseInit := false, init := none, deinit := none, copying := .none
    methods := [⟨"finish", [⟨.read, "self", .struct anyHasherName⟩], .num (.int .uint64), [], none, false⟩]
    conformances := ["Hasher"], archetype := true, required := ["finish"] }

/-- The type whose hash a value of type `t` has: a view, or what holds one, has the same whatever its origin
(#1822). -/
def hashedTy : Ty → Ty
  | .struct s =>
    let (b, os) := heldParts s
    .struct (if isAppliedName b then b else heldName b (os.map fun (k, _) => (k, .open)))
  | .listIter u (.view _) | .listIter u (.held ..) => .listIter u (.view .reading)
  | t => t

/-- Whether the values of the type `t` have a hash: those of a list, an
array, a view or another type of the library when what they hold has one. -/
def hashable (prog : Program) : Ty → Bool
  | .num _ | .bool | .string => true
  | .list t | .array t _ => hashable prog t
  | .listIter t (.view _) | .listIter t (.held ..) => t == .struct "$text" || hashable prog t
  | .struct s => conformsTo prog (.struct s) "Hashable"
  | _ => false

/-- The statements that take the parts of the `value` of the type `t` into
the `hasher`: the elements of a list, an array, a tuple, a deque, a linked list or a list of indices in order, those of a
view after their number, 1 and
the value that an optional value holds or 0, the number of its type and the
value of a variant, the text of a `StaticString`, the combined hashes of the elements of a set, and those of
the pairs of a dictionary, each of which gives its key and its value to a hasher of its own. -/
def hashParts (prog : Program) (t : Ty) : String :=
  let lines (ls : List String) := String.join (ls.map fun l => "        " ++ l ++ "\n")
  match t with
  | .list _ | .array .. => lines ["for i in range(len(value)):", "    hasher._update(value[i])"]
  | .listIter _ (.view _) =>
    lines ["hasher._update(len(value))", "for i in range(len(value)):", "    hasher._update(value[i])"]
  | .struct s =>
    if let some ts := variantTypes? prog t then
      lines ((List.range ts.length).flatMap fun k => [s!"if len(value._held{k}) != 0:",
        s!"    hasher._update(UInt8({k}))", s!"    hasher._update(value._held{k}[0])"])
    else if isOptionalName s then
      lines ["if value:", "    hasher._update(1)", "    hasher._update(value.value())", "else:", "    hasher._update(0)"]
    else if genericOf? s == some "Set" then
      lines ["var combined = UInt64(0)", "for i in range(len(value._entries)):",
        "    combined = combined ^ Part._of(value._entries[_tableAt(value._table, i)])", "hasher._update(combined)"]
    else if genericOf? s == some "Dict" && copyingOf prog t == .none then
      -- Its hash goes through its pairs, which only one with copyable parts allows.
      lines ["for pair in value.items():", "    pass"]
    else if genericOf? s == some "Dict" then
      let own := (findStruct prog s).any (·.methods.any (·.name == "$pair"))
      let pair := if own then ["    var h = value._pair(j)"] else
        ["    var pair = Hasher()", "    pair._update(value._entries[j].key)", "    pair._update(value._entries[j].value)",
          "    var h = UInt64(_hashDone(pair._state))"]
      lines (["var combined = UInt64(0)", "for i in range(len(value._entries)):", "    var j = _tableAt(value._table, i)"] ++ pair ++
        ["    combined = combined ^ (((h ^ (h << 16)) ^ 89869747) * 3644798167)", "hasher._update(combined)"])
    else if isSequenceTy t then
      lines ["for i in range(len(value._entries)):", "    hasher._update(value._entries[i])"]
    else if isIndexListName s then lines ["for i in range(len(value._lanes)):", "    hasher._update(value._lanes[i])"]
    else if isTupleName s then
      let fields := ((findStruct prog s).map (·.fields)).getD []
      lines (if fields.isEmpty then ["pass"] else fields.map fun (k, _) => s!"hasher._update(value[{k}])")
    else if s == staticName then lines ["hasher._update(value._text)"]
    else lines ["hasher._update(value)"]
  | _ => lines ["hasher._update(value)"]

/-- The text of the type of the elements of a set, whose arguments in brackets are `inner`: all
but what makes the hashers. A set has the hash that the library's hasher gives it whatever
its own is. -/
def elementText (inner : String) : String :=
  let parts := inner.splitOn (", " ++ hashBuilder ++ "[")
  let closing := (parts.getLast?.getD "").toList
  -- What makes the hashers of a set in this one ends with its bracket too.
  if parts.length > 1 && closing.count ']' == closing.count '[' + 1 then (", " ++ hashBuilder ++ "[").intercalate parts.dropLast
  else inner

/-- The type whose hash is part of that of a set of the type `t`. -/
def hashPart (t : Ty) : List Ty :=
  match t with
  | .struct s => if genericOf? s != some "Set" then [] else
    [.struct (appliedName "Hasher" [elementText ((s.drop 4).dropEnd 1).toString])]
  | _ => []

/-- The struct, named `s`, whose static method gives the hash of a value of
the type `t`. -/
def hashDecl (prog : Program) (s : Name) (t : Ty) : Option StructDecl :=
  fromSource ([("K", t), ("HashOf", .struct s), ("Hasher", .struct hasherName), ("AnyHasher", .struct anyHasherName)] ++ (hashPart t).map ("Part", ·))
    [("BODY", hashParts prog t)] hashSource

end MojoGrimoire.Parse
