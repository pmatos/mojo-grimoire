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

/-- The type that `m`, a constant that is not computed yet, is written as. -/
def Meaning.written? : Meaning → Option Expr
  | .later _ _ e .. => (writtenType? e).map fun _ => e
  | _ => none

/-- The program as written with the types that the constants of the blocks around
`sc` are written as, which come before those of the file. -/
def sourceWithLocals (sc : Scope) : M Program := do
  let p := (← get).source
  let locals := sc.names.filterMap fun (x, m) => m.written?.map fun e =>
    { owner := none, name := x, sig := {}, ty := .unknown, value := some e, before := 0 }
  pure { p with constants := locals ++ p.constants }

/-- The head `h` of a function inside the one around `sc`, where the types of the
arguments leave parameters open: these are parameters in brackets too then. -/
def openedHead (sc : Scope) (h : NestedHead) : M NestedHead := do
  let fd : FunDecl := ⟨h.name, h.params, h.result, [], h.places, h.raises⟩
  let (fd, sig) := openedParams (← sourceWithLocals sc) (← ownerOf sc) fd { params := h.brackets, claims := h.claims }
  pure { h with params := fd.params, brackets := sig.params }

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
  let some u ← typeOf sc e | return .unknown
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
  let value := if t == .int then asInt r sc e else r.expr sc e
  let source ← sourceWithLocals sc
  if t == .unknown || isBareType source t then return (t, ← value)
  if (openTy source (← ownerOf sc) 100 true "_0" t).2.isEmpty then
    let t ← r.ty { sc with static := true } t
    return (t, ← if t == .int then asInt r sc e else r.expr sc e)
  let e ← value
  pure (← completedTy r sc t e, e)

end MojoGrimoire.Comptime
