import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Core.Optional
import MojoGrimoire.Parse.Library

/-!
The types that give the hash of a value (#1770), declared by their text.

`Hasher[]` is the hasher that a `__hash__` takes. `Hasher[T]` holds two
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
    def _into(mut hasher: Hasher, value: K):
BODY"

/-- The struct of the hashers. -/
def hasherDecl : Option StructDecl := do
  let sd ← fromSource [("Hasher", .struct hasherName)] [] hasherSource
  pure { sd with conformances := ["Movable", "Deinitable"] }

/-- Whether the values of the type `t` have a hash: those of a list, an
array or another type of the library when what they hold has one. -/
def hashable (prog : Program) : Ty → Bool
  | .num _ | .bool | .string => true
  | .list t | .array t _ => hashable prog t
  | .struct s => conformsTo prog (.struct s) "Hashable"
  | _ => false

/-- The statements that take the parts of the `value` of the type `t` into
the `hasher`: the elements of a list, an array or a tuple in order, and 1
and the value that an optional value holds, or 0. -/
def hashParts (prog : Program) (t : Ty) : String :=
  let lines (ls : List String) := String.join (ls.map fun l => "        " ++ l ++ "\n")
  match t with
  | .list _ | .array .. => lines ["for i in range(len(value)):", "    hasher._update(value[i])"]
  | .struct s =>
    if isOptionalName s then
      lines ["if value:", "    hasher._update(1)", "    hasher._update(value.value())", "else:", "    hasher._update(0)"]
    else if isTupleName s then
      let fields := ((findStruct prog s).map (·.fields)).getD []
      lines (if fields.isEmpty then ["pass"] else fields.map fun (k, _) => s!"hasher._update(value[{k}])")
    else lines ["hasher._update(value)"]
  | _ => lines ["hasher._update(value)"]

/-- The struct, named `s`, whose static method gives the hash of a value of
the type `t`. -/
def hashDecl (prog : Program) (s : Name) (t : Ty) : Option StructDecl :=
  fromSource [("K", t), ("HashOf", .struct s), ("Hasher", .struct hasherName)]
    [("BODY", hashParts prog t)] hashSource

end MojoGrimoire.Parse
