import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Core.Variant
import MojoGrimoire.Parse.DictTypes
import MojoGrimoire.Parse.HashTypes

/-!
The declarations of the types of variants (#2059).

The text of `Variant[A, B]` has one hidden list for each type, and for each
type an initializer that takes a value of it, which converts such a value
where the variant is expected, and the methods that ask for, store and take
one. A type that is listed twice is found at its first place. A variant can
be copied, compared, written and hashed when a value of each of its types
can. It has `set`, which destroys the value it holds, when each of them is
`Deinitable` (#2051).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The lines `ls`, each `n` levels deep. -/
def textLines (n : Nat) (ls : List String) : String :=
  String.join (ls.map fun l => "".pushn ' ' (4 * n) ++ l ++ "\n")

/-- The text of what each variant of `n` types has: `T0`, `T1` and so on
stand for its types, and `V` for the variant. Only the types with the numbers
`ks`, the first of each, have an initializer and methods. What a function gives, after
`init_with=`, goes into the variant without a move, once the old value is destroyed. Of a value of the types `still`,
which nothing says can be moved, the variant only knows whether it holds one. -/
def variantSource (n : Nat) (ks : List Nat) (still : List Nat := []) : String :=
  let all := List.range n
  let made (k : Nat) :=
    textLines 1 [s!"def __init__(out self, *, init_with: def() thin -> T{k}):"] ++
    textLines 2 (all.map (fun i => s!"self._held{i} = List[T{i}]()") ++ [s!"self._held{k}._put(0, init_with())"])
  let asks (k : Nat) :=
    textLines 1 [s!"def _isa{k}(self) -> Bool:"] ++ textLines 2 [s!"return len(self._held{k}) != 0"]
  let one (k : Nat) :=
    textLines 1 ["@implicit", s!"def __init__(out self, var value: T{k}):"] ++
    textLines 2 (all.map fun i => s!"self._held{i} = " ++ if i == k then "[value^]" else s!"List[T{i}]()") ++
    asks k ++ textLines 1 [s!"def _set{k}(mut self, var value: T{k}):"] ++
    textLines 2 (all.map (fun i => s!"self._held{i}.clear()") ++ [s!"self._held{k}.append(value^)"]) ++
    textLines 1 [s!"def _setWith{k}(mut self, init_with: def() thin -> T{k}):"] ++
    textLines 2 (all.map (fun i => s!"self._held{i}.clear()") ++ [s!"self._held{k}._put(0, init_with())"]) ++
    String.join ([("With", "var "), ("Read", "")].map fun (m, conv) =>
      textLines 1 [s!"def _deinit{m}{k}(deinit self, f: def({conv}T{k}) thin -> None):"] ++
      textLines 2 ([s!"ref held = self._held{k}[0]"] ++
        (all.filter (· != k)).map (fun i => s!"_ = len(self._held{i})") ++ [s!"f(self._held{k}._takeFirst())"])) ++
    textLines 1 [s!"def _take{k}(deinit self) -> T{k}:"] ++
    -- The value of another type outlives the failure to take one of this type.
    textLines 2 ([s!"ref held = self._held{k}[0]"] ++
      (all.filter (· != k)).map (fun i => s!"_ = len(self._held{i})") ++ [s!"return self._held{k}._takeFirst()"])
  let moved := ks.filter (!still.contains ·)
  let two (i o : Nat) :=
    textLines 1 [s!"def _replace{i}_{o}(mut self, var value: T{i}) -> T{o}:"] ++
    textLines 2 [s!"var old = self._held{o}._takeFirst()", s!"self._held{i}.append(value^)", "return old^"]
  "struct V:\n" ++ textLines 1 (if n == 0 then ["pass"] else all.map fun k => s!"var _held{k}: List[T{k}]") ++
    String.join (moved.map made) ++ String.join (ks.map fun k => if still.contains k then asks k else one k) ++
    String.join (moved.flatMap fun i => moved.map (two i))

/-- The comparison of two variants of `n` types: they are equal when both
hold a value of the same type and these are. -/
def equalVariantSource (n : Nat) : String :=
  let compare (m op other : String) :=
    textLines 1 [s!"def {m}(self, other: V) -> Bool:"] ++
    String.join ((List.range n).map fun k =>
      textLines 2 [s!"if len(self._held{k}) != 0 and len(other._held{k}) != 0:"] ++
      textLines 3 [s!"return self._held{k}[0] {op} other._held{k}[0]"]) ++
    textLines 2 [s!"return {other}"]
  "struct V:\n" ++ compare "__eq__" "==" "False" ++ compare "__ne__" "!=" "True"

/-- The method that writes a variant of the types `ts`: the value that it
holds. -/
def writtenVariantSource (ts : List Ty) : String :=
  "struct V:\n" ++ textLines 1 ["def write_to(self, mut writer: Some[Writer]):"] ++
    (if ts.isEmpty then textLines 2 ["pass"] else "") ++
    String.join (ts.zipIdx.map fun (t, k) =>
      textLines 2 [s!"if len(self._held{k}) != 0:"] ++
      textLines 3 [if t == .noneType then "writer._writeOne(\"None\")" else s!"writer._writeOne(self._held{k}[0])"])

/-- The struct of the variants of the types `ts`, named `s`. -/
def variantDecl (prog : Program) (s : Name) (ts : List Ty) : Option StructDecl := do
  let n := ts.length
  let firsts := (List.range n).filter fun k => ts.findIdx (some · == ts[k]?) == k
  let read := fromSource (("V", .struct s) :: ts.zipIdx.map fun (t, k) => (s!"T{k}", t)) []
  let copies := ts.map (copyingOf prog)
  let equal := ts.all fun t => t != .noneType && heldEquatable prog t
  let writes := ts.all fun t => t == .noneType || heldPrintable prog t
  let dies := !ts.any (lacksBound prog · "Deinitable")
  let still := firsts.filter fun k => ts[k]?.any fun t => isArchetype prog (typeName t) && lacksBound prog t "Movable"
  let sd ← joined ((read (variantSource n firsts still)).toList ++
    (if equal then (read (equalVariantSource n)).toList else []) ++
    (if writes then (read (writtenVariantSource ts)).toList else []))
  pure { sd with
    methods := (if dies then sd.methods else sd.methods.filter (!·.name.startsWith "$set")) ++ sd.earlierInits.mapIdx fun i fd => { fd with name := overloadName fd.name (i + 1) }
    copying := if copies.contains .none then .none else if copies.contains .explicit then .explicit else .implicit
    conformances := ownTraits prog ts ++ (if equal then ["Equatable"] else []) ++
      (if writes then ["Writable"] else []) ++ (if ts.all (heldHashable prog) then ["Hashable"] else []) }

end MojoGrimoire.Parse
