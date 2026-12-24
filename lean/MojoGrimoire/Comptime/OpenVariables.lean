import MojoGrimoire.Comptime.Meaning

/-!
The type of a variable that its first value completes (#2052).

In `var x: P[3, _] = e` the value gives what is open, by its type or by a
conversion that tells it. Then the variable has that one type
(`tests/sweep/open-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The struct around the scope `sc`, as the source names it. -/
def ownerOf (sc : Scope) : M (Option Name) := do
  match sc.names.lookup "Self" with
  | some (.type (.struct x)) => pure (((← get).structs.lookup x).map (·.1))
  | _ => pure none

/-- Whether an argument in brackets of the type `t` is an open type itself, which
no variable has (`openTy`). -/
def holdsOpen (p : Program) (owner : Option Name) (t : Ty) : Bool :=
  let open_ (u : Ty) := u != .struct "_" && !(openTy p owner 100 false "" u).2.isEmpty
  match t with
  | .list u | .array u _ => open_ u
  | .fn ps _ _ => ps.toList.any (open_ ·.2.2)
  | .struct s => (splitText s).2.any (·.any fun (_, e) => (writtenType? e).any open_)
  | _ => false

/-- The type of a variable that is declared with the type `t` and has the
first value `e`, read already, when `t` leaves parameters open. A bare type of
a list or a vector is left to `MojoGrimoire.Parse.bareDecl`. -/
def completedTy (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M Ty := do
  let static := { sc with static := true }
  let source := (← get).source
  let owner ← ownerOf sc
  let (p, qs) := openTy source owner 100 true "_0" t
  if qs.isEmpty then return ← r.ty static t
  if holdsOpen source owner t then reject sc (.typeMismatch (.struct "AnyType") t)
  let some u ← typeOf sc e | return .unknown
  let u := match p, u with
    | .list _, .array u _ => if e matches .list .. then .list u else .array u 0
    | _, u => u
  let names := qs.map (·.name)
  let lengths := (qs.filter (·.bounds == ["SIMDLength"])).map (·.name)
  let found ← matchOrConvert r static p (settledTy u) e { names, lengths }
  if found.misfit || names.any fun x => (found.got.lookup x).isNone then
    -- A literal of a list is no vector of an unknown length.
    let literal := e matches .list .. && !(splitText (Print.tyText p)).2.isEmpty && (Print.tyText p).startsWith "SIMD["
    reject sc (if literal then .noMatchingInit t else .typeMismatch t u)
  r.ty { static with names := found.got ++ sc.names } p

/-- The type `t` and the first value `e` of a variable. -/
def openVariable (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M (Ty × Expr) := do
  let value := if t == .int then asInt r sc e else r.expr sc e
  let source := (← get).source
  if t == .unknown || isBareType source t then return (t, ← value)
  if (openTy source (← ownerOf sc) 100 true "_0" t).2.isEmpty then
    let t ← r.ty { sc with static := true } t
    return (t, ← if t == .int then asInt r sc e else r.expr sc e)
  let e ← value
  pure (← completedTy r sc t e, e)

end MojoGrimoire.Comptime
