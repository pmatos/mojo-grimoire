import MojoGrimoire.Comptime.Hidden
import MojoGrimoire.Comptime.OpenedHeads

/-!
Closures with parameters in brackets (#2504): `f[3](x)` calls one, and `f[3]` alone is no
value, since a method of a value is none. That holds of a `lambda` with brackets too, where it stands.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether `t` is the type of a closure. -/
def isClosure (t : Ty) : M Bool := do
  let st ← get
  pure (match t with
    | .struct s => (st.closures.lookup s).isSome
    | _ => false)

/-- Whether the value at the place `p` is a closure with parameters in
brackets, or another value that is called with them. -/
def isOpenClosure (sc : Scope) (p : Place) : M Bool := do
  let st ← get
  if st.closures.isEmpty && !st.opens then return false
  match ← typeOf sc (.place p) with
  | some (.struct s) => pure (signature? st.source ((((st.structs.lookup (heldStruct s)).map (·.1)).getD s) ++ ".__call__")).isSome
  | _ => pure false

/-- The place `q` before the brackets at the end of `e`, `q[3]` or `q[]`, with what stands in them. -/
def bracketsAfter? : Expr → Option (Place × List BracketArg)
  | .place (.index q i) => some (q, indexArgs i)
  | .method q "__getitem__" [] | .place (.deref _ (.method q "__getitem__" [])) => some (q, [])
  | _ => none

/-- The place in the running program of the closure with parameters in brackets that `q` names, if it names one. -/
def openClosure? (r : Reader) (sc : Scope) (q : Place) : M (Option Place) := do
  if sc.static then return none
  let checked (p : Place) : M (Option Place) := do pure (if ← isOpenClosure sc p then some p else none)
  match q with
  | .deref _ e@(.call "$lambda" _) =>
    if (← e.lambda?.mapM (openedHead sc ·.1)).any (·.sig != {}) then some <$> r.place sc q else pure none
  | .var x =>
    if (← get).closures.isEmpty && !(← get).opens then return none
    match sc.names.lookup (sc.real x) with
    | some .dynamic => checked (.var (sc.real x))
    | some (.held p) => checked p
    | _ => pure none
  | q =>
    if (← get).closures.isEmpty && !(← get).opens || !((← r.known sc q) matches none | some (.held _)) then return none
    checked (← r.place sc q)

end MojoGrimoire.Comptime
