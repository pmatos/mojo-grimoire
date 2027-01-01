import MojoGrimoire.Comptime.Meaning
import MojoGrimoire.Comptime.OpenedHeads

/-!
The type of a variable that its first value completes (#2052).

In `var x: P[3, _] = e` the value gives what is open, by its type or by a
conversion that tells it. Then the variable has that one type
(`tests/sweep/open-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether an argument in brackets of the type `t` is an open type itself, which
no variable has (`openTy`). -/
def holdsOpen (p : Program) (owner : Option Name) (t : Ty) : Bool :=
  let open_ (u : Ty) := u != .struct "_" && !(openTy p owner 100 false "" u).2.isEmpty
  match t with
  | .list u | .array u _ => open_ u
  | .fn ps _ _ => ps.toList.any (open_ ·.2.2)
  | .struct s => (splitText s).2.any (·.any fun (_, e) => (writtenType? e).any open_)
  | _ => false

/-- Whether the types `v` and `u` differ only in parameters whose default values
name one that `p`, an open type whose open parameters have names, leaves open
itself. `v` is `p` with those default values, and `u` the type of the first value of
a variable declared with `p`. -/
def fitsLoosely (r : Reader) (sc : Scope) (p v u : Ty) : M Bool := do
  let .struct s := p | return false
  let some (g, sig, given, pairs) ← appliedOf r sc s | return false
  let st ← get
  let (some vs, some us) := (valuesOf st g v, valuesOf st g u) | return false
  let opened := pairs.filterMap fun (q, e) => match e with
    | .place (.var x) => if isOpened x then some q else none
    | _ => none
  let isFree (q : CtParam) := (given.lookup q.name).isNone && (pairs.lookup q.name).isNone &&
    q.default.any fun e => opened.any (Expr.names · e)
  let text (values : List (Name × Meaning)) (q : CtParam) := (values.lookup q.name).map (meaningText st.table)
  pure (sig.params.all fun q => isFree q || text vs q == text us q)

/-- The type of a variable that is declared with the type `t` and has the
first value `e`, read already, when `t` leaves parameters open. A bare type of
a list or a vector is left to `MojoGrimoire.Parse.bareDecl`. -/
def completedTy (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M Ty := do
  let static := { sc with static := true }
  let source ← sourceWithLocals sc
  let owner ← ownerOf sc
  let (p, qs) := openTy source owner 100 true "_0" t
  if qs.isEmpty then return ← r.ty static t
  if holdsOpen source owner t then reject sc (.typeMismatch (.struct "AnyType") t)
  let written : Bool := match e with
    | .list .unknown _ => true
    | .call f _ => f == setCall || f == dictCall
    | _ => false
  if (e == .list .unknown [] && isSequence p) || e == bracesCall [] [] then reject sc (.noMatchingInit t)
  if let .call "$comp" [c] := e then
    -- The elements come too late to give the parameters.
    let made := [("append", "List"), ("add", "Set"), ("__setitem__", "Dict")].lookup (compMethod c)
    let _ ← typeOf sc e
    reject sc (if made == genericIn? p then .typeMismatch t .unknown else .missingMethod t (compMethod c))
  let some u ← givenTy sc p e | return .unknown
  let u := match p, u with
    | .list _, .array u _ => if e matches .list .. then .list u else .array u 0
    | _, u => u
  let names := qs.map (·.name)
  let lengths := (qs.filter (·.bounds == ["SIMDLength"])).map (·.name)
  let found ← matchOrConvert r static p (settledTy u) e { names, lengths }
  if found.misfit || names.any fun x => (found.got.lookup x).isNone then
    -- An error of the brackets comes first.
    if let .struct s := t then let _ ← r.known static (.var s)
    -- A literal of elements is given to an initializer, and any other value converted.
    reject sc (if written then .noMatchingInit t else .typeMismatch t u)
  let v ← r.ty { static with names := found.got ++ sc.names } p
  pure (if ← fitsLoosely r static p v u then u else v)

/-- The type `t` and the first value `e` of a variable. -/
def openVariable (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M (Ty × Expr) := do
  let value := r.expr sc e
  let source ← sourceWithLocals sc
  if t == .unknown || isBareType source t then return (t, ← value)
  if (openTy source (← ownerOf sc) 100 true "_0" t).2.isEmpty then
    let t ← r.ty { sc with static := true } t
    return (t, ← value)
  let e ← value
  pure (← completedTy r sc t e, e)

end MojoGrimoire.Comptime
