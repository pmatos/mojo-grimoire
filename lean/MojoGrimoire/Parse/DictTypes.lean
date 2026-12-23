import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Core.Dict
import MojoGrimoire.Parse.DictSource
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

/-- Whether the type `t` can be that of the keys of a dictionary. -/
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
  [hasherName, entry, optionalName (Print.tyText v), optionalName entry]

/-- The struct that the first of `parts` declares, with the methods of the
other parts too. -/
def joined : List StructDecl → Option StructDecl
  | [] => none
  | sd :: parts => some { sd with
      methods := sd.methods ++ parts.flatMap (·.methods)
      statics := sd.statics ++ parts.flatMap (·.statics) }

/-- The struct of the dictionaries from `k` to `v`, named `s`. -/
def dictDecl (prog : Program) (s : Name) (k v : Ty) : Option StructDecl := do
  let [_, entry, maybe, maybeEntry] := dictParts k v | none
  let σ := [("K", k), ("V", v), ("Pairs", .struct s), ("Entry", .struct entry),
    ("Maybe", .struct maybe), ("MaybeEntry", .struct maybeEntry),
    ("Hasher", .struct hasherName)]
  let read := fromSource σ [("KEY", errorTyText k)]
  let copies := copyingOf prog k != .none && copyingOf prog v != .none
  let equal := copies && v != .noneType && equatable prog v
  let writes := printable prog k && printable prog v
  let sd ← joined ((read dictSource).toList ++ (if copyingOf prog v != .none then (read lookedUpDictSource).toList else []) ++
    (if copies then (read copiedDictSource).toList else []) ++
    (if equal then (read equalDictSource).toList else []) ++
    (if writes then (read writtenDictSource).toList else []))
  pure { sd with
    copying := if copies then .explicit else .none
    methods := if [k, v].any (lacksBound prog · "Deinitable") then sd.methods.filter (·.name != "clear") else sd.methods
    conformances := ownTraits prog [k, v] ++ ["Sized", "Boolable", "Defaultable"] ++
      (if equal then ["Equatable"] else []) ++ (if writes then ["Writable"] else []) }

end MojoGrimoire.Parse
