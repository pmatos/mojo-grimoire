import Lean.Data.Json
import MojoGrimoireSuite.Json

/-!
Tests of the reader of the `.cases.json` files, `MojoGrimoireSuite.Json`: it
reads what `Lean.Json` reads, and rejects text that is not JSON.
-/

namespace MojoGrimoireTest.Suite.Json

open MojoGrimoireSuite

mutual

/-- Whether the two readers' values are the same. A number is compared by
its text. -/
def same : Json → Lean.Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == toString b
  | .str a, .str b => a == b
  | .arr ⟨as⟩, .arr bs => sameItems as bs.toList
  | .obj ⟨ms⟩, b => match b.getObj? with
    | .ok kvs => ms.length == kvs.size && sameMembers ms b
    | .error _ => false
  | _, _ => false

/-- `same` of each item, in order. -/
def sameItems : List Json → List Lean.Json → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sameItems as bs
  | _, _ => false

/-- `same` of each member and the one of its name. -/
def sameMembers : List (String × Json) → Lean.Json → Bool
  | [], _ => true
  | (k, a) :: rest, b => (match b.getObjVal? k with
    | .ok v => same a v
    | .error _ => false) && sameMembers rest b

end

/-- Whether both readers read `text`, as the same value. -/
def agree (text : String) : Bool :=
  match Json.parse text, Lean.Json.parse text with
  | .ok a, .ok b => same a b
  | _, _ => false

#guard agree "{\"template\": \"a.template\", \"cases\": [{\"name\": \"x\", \"statements\": [\"a\", \"b\"], \"class\": null}]}"
#guard agree "[]"
#guard agree "{}"
#guard agree " [ [ ] , { } , [ 1 , -25 , true , false , null ] ] \n"
#guard agree "\"a\\\"b\\\\c\\/d\\ne\\tf\\rg\\bh\\fi\""
#guard agree "\"\\u0041\\u00e9\\u2014 é — {[,:]}\""
#guard !agree "[1] 2"

-- Both reject what is not JSON.
#guard ["", "[", "[1", "[1,]", "{\"a\"}", "{\"a\":}", "{1: 2}", "\"a", "nul", "[1 2]", "\"\\x\"", "\"\\u00g0\""].all
  fun t => !(Json.parse t).isOk && !(Lean.Json.parse t).isOk

end MojoGrimoireTest.Suite.Json
