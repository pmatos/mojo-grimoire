import MojoGrimoire.Check.HashCalls
import MojoGrimoire.Core.Dict

/-!
The calls on hash tables and hashes that the methods of dictionaries and
sets make (#1770), which no program can write. A table is passed as a list
of `Int`s, and a hash or the state of a hasher as the `Int` with its bits.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The parameters and the result of the calls on a table, of the search for a
text in another, and of the call that fails when it is instantiated. -/
def tableCalls : List (Name × List Ty × Ty) :=
  let table := Ty.list .int
  [("$tableNew", [.int], table),
   ("$tableCrowded", [table], .bool),
   ("$tableLoose", [table], .bool),
   ("$tablePacked", [table], table),
   ("$tableRebuilt", [table], table),
   ("$tableMoves", [table], table),
   ("$tableFind", [table, .int, .int], .int),
   ("$tablePlace", [table, .int], .int),
   ("$tableAdded", [table, .int], table),
   ("$tableRemoved", [table, .int], table),
   ("$tablePopped", [table, .int], table),
   ("$tableCleared", [table], table),
   ("$tableAt", [table, .int], .int),
   ("$tableNext", [table, .int], .int),
   ("$tablePlaced", [table, .int], .int),
   ("$tableHash", [table, .int], .int),
   ("$keywordHash", [.string], .int),
   ("$textIn", [.string, .string], .bool),
   (typeMissing, [], .noneType)]

/-- The signature of the callee `f` when it is a call on a table: it reads
its arguments and gives a value. -/
def tableSig (f : Name) : Option Signature :=
  if !f.startsWith "$" then none else
  (tableCalls.lookup f).map fun (ts, r) => readingSig ts r

end MojoGrimoire.Check
