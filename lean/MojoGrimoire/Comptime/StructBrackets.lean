import MojoGrimoire.Core.Extension
import MojoGrimoire.Comptime.TraitDefaults

/-!
A parameter in brackets of an extension's method that has the name of one of the struct's (#2503).

The struct cannot declare such a method, but an extension can. A call gives that parameter by its place alone. When it does
not, the argument of the struct stands for it, before its default value and whatever the arguments of the
call are.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The brackets `brackets` of a call of the method `m` of `p`, a value or a type, with what the type gives an
extension's method in them. A method that is named on the type and takes the value as an argument infers them. -/
def withStructBrackets (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets : List BracketArg) :
    M (Except CheckError (List BracketArg)) := do
  let st ← get
  if st.source.mark.isEmpty || st.source.decorators.isEmpty then return .ok brackets
  let isStatic := match ← r.known sc p with
    | some (.type _) => true
    | _ => false
  let some (.struct x) ← receiverTy r sc p | return .ok brackets
  -- Reading the receiver may make the type.
  let st ← get
  let some (s, outer) := st.structs.lookup (heldStruct x) | return .ok brackets
  let some sd ← sourceStruct? s | return .ok brackets
  let named := sd.methods.zipIdx.filter (·.1.name == m)
  let shadows := (named.zipIdx.findSome? fun ((fd, k), i) =>
    if (st.source.extensionOf (overloadName (s ++ "." ++ m) i)).isNone || (isStatic && !sd.staticAt k && !fd.params.isEmpty) then none else
    let ps := ((signature? st.source (signatureKey (some s) m i)).getD {}).params
    let same := ps.zipIdx.filter fun (q, _) => (outer.lookup q.name).isSome
    if same.isEmpty then none else some same).getD []
  if let some (x, _) := brackets.find? fun (x, _) => shadows.any fun (q, _) => x == some q.name then
    return .error (.unexpectedKeyword (x.getD ""))
  let positional := brackets.countP (·.1.isNone)
  return .ok (brackets ++ (shadows.filter (positional ≤ ·.2)).filterMap fun (q, _) =>
    match outer.lookup q.name with
    | some (.type t) => some (some q.name, typeValue t)
    | some (.value e _) => some (some q.name, e)
    | _ => none)

end MojoGrimoire.Comptime
