import MojoGrimoire.Comptime.OpenGetters

/-!
Subscripts and attributes whose index or name is a parameter in brackets (#2047): `q[i]`
is `q.__getitem_param__[i]()` when the struct has that method and `i` is known at compile
time, or when it has no `__getitem__`. In the same way `q.x` is
`q.__getattr_param__["x"]()`.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The call that reads the place `p`, if a method that takes the index or the name as a
parameter answers it. -/
def parameterPart? (r : Reader) (sc : Scope) (p : Place) : M (Option Expr) := do
  let some (q, x, args) := (match p with
    | .index q i => some (q, none, (indices? i).getD [i])
    | .field q x => some (q, some x, [.str x])
    | _ => none) | return none
  let m := if x.isSome then "__getattr_param__" else "__getitem_param__"
  if !(← isOpenMethod m) then return none
  match ← r.known sc q with
  | none | some .dynamic | some (.held _) => pure ()
  | some _ => return none
  let some (.struct s) ← typeOf sc (.place (← r.place sc q)) | return none
  let some (g, _) := (← get).structs.lookup s | return none
  let some sd ← instanceDecl? s g | return none
  let has (m : Name) := sd.methods.any (·.name == m)
  if !has m then return none
  if x.any fun k => (sd.fields.lookup k).isSome || has k then return none
  if x.isNone && has "__getitem__" then
    let running := args.any fun e => sc.names.any fun (y, m) => m.isVariable && Expr.names y e
    if running then return none
  return some (.callValue .unknown (.place (.index (.field q m) (match args with | [i] => i | is => indices is))) [])

end MojoGrimoire.Comptime
