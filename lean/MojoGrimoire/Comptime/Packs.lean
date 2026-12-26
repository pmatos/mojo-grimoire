import MojoGrimoire.Comptime.Names
import MojoGrimoire.Comptime.PackUses
import MojoGrimoire.Comptime.PrintedName
import MojoGrimoire.Parse.PackBody

/-!
Parameters whose arguments have a type each, `[*Ts: Trait](*a: *Ts)` (#1917).

A call gives `*Ts` the types of its arguments for `*a`, and the function that it
runs has one parameter for each of them (`packSlot`). In its body an index
known at compile time tells which one `a[i]` is, and which type `Ts[i]` is, so
nothing of `a` or `Ts` is left in the program that runs
(`tests/sweep/variadics/README.md`).

The declaration is checked once, for any number of arguments. There `len(Ts)`
is an unknown value, and each index that the text uses gives a place and a type
of its own (`packIndices`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What `*Ts` stands for in the type of the parameter `p`, when that is `*a: *Ts`. -/
def packTypes? (r : Reader) (sc : Scope) (p : Param) : M (Option (List Ty × List String)) := do
  let some t := packTyName? p.ty | return none
  match ← r.known { sc with static := true } (.var t) with
  | some (.types _ ts texts) => pure (some (ts, texts))
  | some (.value _ t) => reject sc (.typeMismatch (.struct "AnyType") t)
  | _ => outside s!"`*{t}` for the types of arguments"

/-- The parameters `ps` with one for each argument that `*a: *Ts` takes, in the
scope `sc`. These come first (`packFirst`). -/
def withSlots (r : Reader) (sc : Scope) (ps : List Param) : M (List Param) := do
  let all ← ps.mapM fun p => do
    let some (ts, _) ← packTypes? r sc p | pure [p]
    pure (ts.zipIdx.map fun (t, k) => { p with name := packSlot (bareName p.name) k, ty := t })
  let all := all.flatten
  pure (if all.length == ps.length && ps.all (fun p => (packTyName? p.ty).isNone) then all else
    packFirst (·.name) (ps.head?.any (·.name == "self")) all)

/-- The markers `m` of the parameters `ps` when `*a: *Ts` among them takes `n`
arguments. -/
def slotMarkers (ps : List Param) (n : Nat) (m : Markers) : Markers :=
  match ps.findIdx? fun p => (packTyName? p.ty).isSome with
  | some i => { m with star := m.star.map fun s => if s > i then s + n - 1 else s, pack := some (i, n) }
  | none => m

/-- The markers `m` of a declaration with the parameters `ps`, in the scope `sc`,
for the function that stands for it (`slotMarkers`). -/
def withSlotMarkers (r : Reader) (sc : Scope) (ps : List Param) (m : Markers) : M Markers := do
  let sizes ← ps.filterMapM (packTypes? r sc)
  pure (sizes.head?.elim m fun (ts, _) => slotMarkers ps ts.length m)

/-- Which of `n` arguments or types the index `i` tells, where the text of the
declaration uses those at `texts`. -/
def packIndex (r : Reader) (sc : Scope) (n : Nat) (texts : List String) (i : Expr) : M Nat := do
  let .value e _ ← r.meaning { sc with static := true } .int i | reject sc (.typeMismatch .int .unknown)
  if !texts.isEmpty then return (texts.idxOf? (Print.exprText 0 i)).getD 0
  match (plainNorm e).int? with
  | some k => if 0 ≤ k && k < n then pure k.toNat else
      if (← get).checking then pure 0 else reject sc (.typeMismatch .unknown .unknown)
  | none => if (← get).checking then pure 0 else outside "an index that is no number"

/-- The type at the index `i` of `ts`, which `*Ts` stands for. -/
def typeAt (r : Reader) (sc : Scope) (ts : List Ty) (texts : List String) (i : Expr) : M Meaning := do
  pure (.type (ts.getD (← packIndex r sc ts.length texts i) .unknown))

/-- Whether a parameter in the scope `sc` stands for types whose number is unknown. -/
def Scope.usesPacks (sc : Scope) : Bool := sc.names.any fun (_, m) => match m with
  | .types _ _ texts => !texts.isEmpty
  | _ => false

/-- The texts of the indices (`packIndices`) of the parameter that stands for the types
`ts`, whose number is unknown, if there is one. -/
def Scope.packOf? (sc : Scope) (ts : List Ty) : Option (List String) :=
  sc.names.findSome? fun (_, m) => match m with
    | .types _ us texts => if us == ts && !texts.isEmpty then some texts else none
    | _ => none

/-- Which element of a tuple of the types `ts` the index written `i` tells, where a
parameter stands for these types and their number is unknown. -/
def Scope.packedAt? (sc : Scope) (ts : List Ty) (i : Expr) : Option Nat :=
  (sc.packOf? ts).map fun texts => (texts.idxOf? (Print.exprText 0 i)).getD 0

/-- How many types or arguments `m` holds, if it is `*Ts` or `*a: *Ts`. -/
def packSize? (m : Meaning) : M (Option Expr) := do
  let count (t : Name) (n : Nat) : M Expr := do
    if (← get).checking then symbolFor (unknownNorm .int s!"len({t})") .int else pure (.num (.ofInt (.int .int) n))
  match m with
  | .types t ts _ => some <$> count t ts.length
  | .pack p n _ => some <$> count ((packTyName? p.ty).getD "") n
  | _ => pure none

/-- What `e`, which is `a` or `a^`, stands for, if that is known at compile time. -/
def heldBy? (r : Reader) (sc : Scope) (e : Expr) : M (Option (Place × Meaning)) := do
  match e with
  | .place q | .transfer q => pure ((← r.known sc q).map (q, ·))
  | _ => pure none

/-- The places that hold the `n` arguments for the parameter `p`. -/
def packPlaces (p : Param) (n : Nat) : List Place := (List.range n).map fun k => .var (packSlot (bareName p.name) k)

/-- The text of the values `es`, as a tuple is written: `before`, then each
as `shown` gives it, in parentheses, and `after`. -/
def packText (es : List Expr) (before : List Expr := []) (shown : Expr → Expr := id) (after := "") : Expr :=
  .call "String" (before ++ .str "(" :: [Expr.str ", "].intercalate (es.map fun e => [shown e]) ++ [.str (")" ++ after)])

/-- The representation of the arguments for `p`: their types, unless these are
unknown, then each. -/
def packRepr (p : Param) (ts : List Ty) (known : Bool) : Expr :=
  let name : Expr := .str "VariadicPack"
  packText ((packPlaces p ts.length).map .place)
    [if known then .call packHeadCall (name :: ts.map fun t => .list (.array t 0) []) else name] fun e => .call "repr" [e]

/-- The values that a parameter `*ns: X` in brackets stands for, each of its type,
where a call gives them (`bindParams`). -/
def heldValues? : Meaning → Option (Ty × List Expr)
  | .value (.list (.array t _) es) .unknown => some (t, es.map (typed t))
  | _ => none

/-- What a call of `f` with only the values `es` of the type `t`, for which a
parameter in brackets stands, is, when `f` tells of all of them. -/
def callOnValues (f : Name) (t : Ty) (es : List Expr) : Option Expr :=
  match f with
  | "len" => some (.num (.ofInt (.int .int) es.length))
  | "String" => some (packText es)
  | "repr" => some (packText es [.call packHeadCall [.str "ParameterList", .list (.array t 0) []], .str "("]
      (fun e => .call "repr" [e]) ")")
  | _ => none

/-- The arguments for `p` whose type `t` gives no text. -/
def unwritable (sc : Scope) (qs : List Place) : M (Option Place) := do
  let out := (← get).out
  for q in qs do
    if let some t ← typeOf sc (.place q) then
      -- The types of the library that `t` names may not be declared yet.
      let (out, t) := withLibraryTypes out t
      if !printable out t then return some q
  return none

/-- A parameter that a call of a name may give `*e`: whether it comes at the
place of `*e` or after, and the parameter, if the declaration has one. -/
abbrev PackTarget := Param × Nat

/-- What the parameters `ps` of a declaration, but the receiver, have for `*e`: the
one that takes any number of arguments, with the number of those before it. -/
def packTarget? (ps : List Param) : Option PackTarget := do
  let i ← ps.findIdx? fun p => (packOf? p.name).isSome
  pure (← ps[i]?, i)

/-- The arguments `args` of a call with each `*a` replaced by the arguments that `a`
stands for. `targets` are what the declarations that the call may run have for it
(`packTarget?`), or none when the call writes text. `made` is the type that the
call makes a value of, if it does. -/
def spreadPacks (r : Reader) (sc : Scope) (targets : Option (List (Option PackTarget))) (args : List Expr)
    (made : Option Ty := none) : M (List Expr) := do
  let all ← args.zipIdx.mapM fun (e, i) => do
    let .call "$spread" [e'] := e | pure [e]
    let (q, moved) := match e' with
      | .place q => (q, false)
      | .transfer q => (q, true)
      | _ => (.var "", false)
    let some (.pack p n _) ← r.known sc q | pure [e]
    let owned := p.conv == .owned
    let taken (d : Option PackTarget) : Option CheckError := match d with
      | none => some .badUnpack
      | some (d, k) =>
        if i < k then some .badUnpack
        else if (packTyName? d.ty).isNone then some (.typeMismatch d.ty .unknown)
        else if (d.conv == .owned) != owned || d.conv == .mutable && p.conv != .mutable then some .badUnpack
        else if owned && !moved then some (.implicitCopy (.struct "VariadicPack"))
        else none
    let wrong ← match targets with
      | none => if owned then pure (some .badUnpack) else do
        pure ((← unwritable sc (packPlaces p n)).map fun _ => .typeMismatch (.struct "Writable") .unknown)
      | some ds => pure (if ds.any fun d => (taken d).isNone then none else ds.findSome? taken <|> some .badUnpack)
    if let some e := wrong then
      return [← erroneous sc (match made with | some t => .noMatchingInit t | none => e)]
    pure ((packPlaces p n).map fun q => if moved then .transfer q else .place q)
  pure all.flatten

/-- The names of what the parameters `ps` of the body being read take, before
`names`, and the statements `ss` of the body, with the uses that keep the
arguments for a `var *a` together (`Stmt.withPackUses`). -/
def withPackNames (r : Reader) (sc : Scope) (ps : List Param) (ss : List Stmt) : M (List (Name × Meaning) × List Stmt) := do
  let mut names := sc.names
  let mut ss := ss
  for p in ps do
    if let some (ts, texts) ← packTypes? r sc p then
      let x := bareName p.name
      names := (x, .pack p ts.length texts) :: names.filter (·.1 != x)
      let unused := unusedBefore ps ss
      if p.conv == .owned then ss := Stmt.blockWithPackUses x [x] ss
      ss := unused ++ ss
  pure (names, ss)

end MojoGrimoire.Comptime
