import MojoGrimoire.Check.ErrorTypes
import MojoGrimoire.Core.TextTemplate
import MojoGrimoire.Parse.Library
import MojoGrimoire.Parse.OptionalTypes

/-!
The types of the t-strings that another value holds (#1820).

A list, a tuple or an optional value holds a t-string as a struct, whose fields
are the parts of the t-string: a pointer to what a hole names, and any other value
itself. So the type names the origins of its holes, and no two t-strings have one
type.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of the t-string numbered `k` with parts of the types `ts`, as another value holds it. -/
def templateTy (k : Nat) (ts : List Ty) : Ty := holdingTy (fun xs => appliedName valueTemplate (toString k :: xs)) ts

/-- The name of the field with the part `i`, which the text of the library writes as `_part0`. -/
def templateField (i : Nat) : Name := s!"$part{i}"

/-- The struct of the t-strings of the type named `s` with parts of the types `ts`: it can be moved and
written. A pointer writes what it points to. `repr` of one tells nothing of its parts. -/
def valueTemplateDecl (s : Name) (ts : List Ty) : Option StructDecl := do
  let fields := ts.zipIdx.map fun (t, i) => (templateField i, t)
  let writes := ts.zipIdx.map fun (t, i) =>
    s!"        writer._writeOne(self._part{i}{if t matches .listIter _ (.pointer ..) then "[]" else ""})"
  let sd ← fromSource [("TString", holderTy s)] []
    ("\n".intercalate ("struct TString(Movable, Writable):" ::
      "    def write_to(self, mut writer: Some[Writer]):" :: (if writes.isEmpty then ["        pass"] else writes) ++
      ["    def write_repr_to(self, mut writer: Some[Writer]):", "        writer._writeOne(\"TString()\")"]) ++ "\n")
  pure { sd with name := s, fields, fieldwiseInit := true, copying := .none }

end MojoGrimoire.Parse
