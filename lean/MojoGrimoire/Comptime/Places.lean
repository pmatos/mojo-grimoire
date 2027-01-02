import MojoGrimoire.Comptime.Expression
import MojoGrimoire.Comptime.LambdaArguments
import MojoGrimoire.Comptime.OwnIndex
import MojoGrimoire.Comptime.MethodConstants
import MojoGrimoire.Comptime.OpenClosures

/-!
The places of a program with every name of compile-time code replaced by what it stands for.
A part of a constant is a part of the value that is made for the use.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The place that holds the value `e` of a constant while an operation uses
it. -/
def heldPlaceOf (e : Expr) : M Place := do
  let n := (← get).fresh
  modify fun st => { st with fresh := n + 1 }
  pure (.deref s!"$ref{100000 + n}" e)

/-- The index `i'` of `q`, which stands for the index `i` as written. An element
of a tuple is told by a literal. In the pass that computes nothing, the first
one stands for an unknown one if all have the same type. -/
def indexOf (sc : Scope) (i : Expr) (q : Place) (i' : Expr) : M Expr := do
  if i == i' && !sc.usesPacks then return i'
  let some t ← typeOf sc (.place q) | return i'
  let .fn ps r _ := writtenTy t | return i'
  if appliedGeneric? r != some "Tuple" then return i'
  if let some k := sc.packedAt? (ps.toList.map (·.2.2)) i then return .int k
  if i == i' then return i'
  match (plainNorm i').int?, ps.toList.map (·.2.2) with
  | some n, _ => pure (.int n)
  | none, t :: ts => if ts.all (· == t) then pure (.int 0) else pure i'
  | none, [] => pure i'

/-- Whether the type `t`, as written or as declared, is one of variants, whose
subscripts are types (#2059). -/
def isVariantType (t : Ty) : Bool :=
  match writtenTy t with
  | .fn _ g _ => appliedGeneric? g == some "Variant"
  | _ => false

/-- The operand that a conditional expression on a literal chooses, or `e`. -/
def chosenOperand (e : Expr) : Expr :=
  match e with
  | .call "$if" [c, a, b] => match plainNorm c with
    | .bool true => a
    | .bool false => b
    | _ => e
  | e => e

/-- The index `i` of the tuple at the place `q`, where it is an expression that is computed at
compile time, as in `t[num(1)]`. The value of a call is not known while the declaration is
checked: the element then has a type only if all have the same one. Otherwise nothing can be
done with it, as with one past the end. A literal of several elements is no integer, and is read
so only once (`Scope.reread`, #2474). -/
def computedIndex? (r : Reader) (sc : Scope) (q : Place) (i : Expr) : M (Option Expr) := do
  let chosen := chosenOperand i
  if chosen != i && (plainNorm chosen).int?.isSome then return some chosen
  if (indices? i).isSome || (plainNorm i).int?.isSome || i matches .place (.var _) then return none
  let some t ← typeOf sc (.place q) | return none
  if isVariantType t then return none
  let some (u :: us) := tupleParts? (← get).out t | return none
  if sc.static || sc.reread then if let .list _ (_ :: _ :: _) := i then unless us.all (· == u) || exprRunsCall i do return none
  let .value e _ ← r.meaning { sc with static := true } .int i | return none
  if let some k := (plainNorm e).int? then return some (.int k)
  if us.all (· == u) then return some (.int 0)
  pure (if exprRunsCall i then some (.int (us.length + 1)) else none)

/-- The call of the method with parameters in brackets that reads the part `p`
of a value, or that writes `value` to it, and is written `call`. -/
def partCall (r : Reader) (sc : Scope) (p : OpenPart) (call : Name) (value : Option Expr := none) : M Expr := do
  let m := p.method value.isSome
  let args ← (← withLambdas r sc (methodsOf m (some (.struct p.struct))) (p.args ++ value.toList)).mapM (r.expr sc)
  let m' ← methodOpen r sc p.struct m call (some (.place p.owner)) [] args
  if m'.startsWith "$error" then return .call m' []
  if isNoMatchName m' || isAmbiguousName m' then return .method p.owner m' args
  callMethod r (some p.struct) m
  let more ← methodPasses sc p.struct m' args
  if more.isEmpty then keep sc p.owner
  pure (.call (methodCallee p.struct m') (.place p.owner :: args ++ more))

/-- The part of a value that the place `p` names, when a method with parameters in brackets reads it, or none of
several takes its arguments (`openPart?`). Where one of several without brackets does, the types choose among those. -/
def openRead? (r : Reader) (sc : Scope) (p : Place) : M (Option OpenPart) := do
  let some part ← openPart? r sc p | return none
  unless part.byTypes do return some part
  let before ← get
  match ← partCall r sc part (Print.exprText 0 (.place p)) with
  | .call f _ => if f == methodCallee part.struct (part.method false) then set before; return none
  | _ => pure ()
  return some part

/-- What `q[i]` is when `q` is a pack of two registers, `_RegisterPackType[A, B]`:
the value of one of them, which no code can change. -/
def packPart? (r : Reader) (sc : Scope) (q : Place) (i : Expr) : M (Option Expr) := do
  unless (← get).source.imported.contains "_RegisterPackType" do return none
  let some t@(.struct s) ← typeOf sc (.place q) | return none
  let some ("_RegisterPackType", _) := (← get).structs.lookup (heldStruct s) | return none
  let read (m : Name) : M (Option Expr) := do
    callMethod r (some s) m
    pure (some (.method q m []))
  let i' ← r.expr sc i
  match (plainNorm i').int? with
  | some 0 => read "_read0"
  | some 1 => read "_read1"
  -- An element that is not there, or not known, has no type that can be used.
  | some _ => some <$> erroneous sc (.notPrintable t)
  | none =>
    let running := sc.names.any fun (x, m) => m.isVariable && Expr.names x i
    some <$> erroneous sc (if running then .valueAsType (placeRoot q) else .notPrintable t)

/-- The call of the method with parameters in brackets that reads the place `p`, if one does, or what `p`
stands for when it is a method that nothing calls (`uncalledReference?`, `openMethodError?`). -/
def readPart? (r : Reader) (sc : Scope) (p : Place) : M (Option Expr) := do
  unless sc.static do if let some e ← uncalledReference? r sc p then return some e
  match ← openMethodError? r sc p, sc.static with
  | none, _ => pure ()
  | some (.arityMismatch f 1 0), false => return some (.call (typeValueName (openFunctionName f)) [])
  | some why, _ => return some (← erroneous sc why)
  if let some e ← parameterPart? r sc p then return some (← r.expr sc e)
  if let some (q, _) := bracketsAfter? (.place p) then
    if (← openClosure? r sc q).isSome then return some (← erroneous sc (.unsupportedBoundMethod "__call__"))
  if let some e ← numberDType? sc p then return some (← runningDType r e)
  if let .index (.field (.var "DType") k) _ := p then
    if (NumTy.ofDType? k).isSome && (← sourceStruct? "DType").all isLibraryDType then return some (← erroneous sc (.notAList dtypeTy))
  let some part ← openRead? r sc p | return none
  some <$> partCall r sc part (Print.exprText 0 (.place p))

/-- One step of the reading of a place. -/
def placeStep (r : Reader) (sc : Scope) (p : Place) : M Place := do
  match ← r.known sc p with
  | some .dynamic => if sc.static then heldPlaceOf (← use r sc (placeRoot p) .dynamic) else pure p
  | some (.value (.place q) _) => pure q
  | some (.held q) => if sc.static then heldPlaceOf (← use r sc (placeRoot p) (.held q)) else pure q
  | some m@(.value ..) => heldPlaceOf (← use r sc "" m)
  | some (.type (.struct s)) => pure (.var (heldStruct s))
  | some (.type t) => pure (.var (Print.tyText t))
  | some (.traits _) => pure p
  | some m => heldPlaceOf (← use r sc (placeRoot p) m)
  | none => do
    if let some e ← readPart? r sc p then return ← heldPlaceOf e
    match p with
    | .var x => do
      if let some (h, parts) := nameParts x then
        if (← r.known sc (.var h)).any (·.subscripts) then
          if let some p := subscriptOf h parts then return ← r.place sc p
      pure (.var x)
    | .field q k => do
      let q' ← r.place sc q
      -- `S.m` may name a method of the struct `S`, as a value that something calls.
      if let .var s := q' then
        unless (sc.names.lookup s).any (·.isVariable) do callMethod r (some s) k
      pure (.field q' k)
    | .index q i => do
      if let some (.pack a n texts) ← r.known sc q then
        return .var (packSlot (bareName a.name) (← packIndex r sc n texts i))
      if (← r.known sc q) matches some (.type _) then
        return ← heldPlaceOf (← erroneous sc (.arityMismatch (placeRoot q) 0 1))
      if let some (.value _ t) ← r.known sc q then
        if let some err := unreadIndex? (← get).out t i then return ← heldPlaceOf (← erroneous sc err)
      let constant ← r.known sc q
      if let some t ← (if let some (.value _ t) := constant then pure (some t) else typeOf sc (.place q)) then
        if isVariantType t then if let some (.type u) ← typeOrTraits? r sc i then
          let whole ← r.place sc q
          -- The use of a constant that cannot be made here is the error, whatever is read of it.
          return if whole matches .deref _ (.call ..) && !sc.static && !madeImplicitly (← get).out t then whole else .index whole (typeValue u)
      if let some e ← packPart? r sc (← r.place sc q) i then return ← heldPlaceOf e
      if let some k ← computedIndex? r sc q i then
        return ← if (plainNorm k).int?.isSome then pure (.index (← r.place sc q) k) else heldPlaceOf k
      let i ← ownIndex r sc (← r.place sc q) i
      let inner := if i matches .list _ (_ :: _ :: _) then { sc with reread := true } else sc
      pure (.index (← r.place sc q) (← indexOf sc i (← r.place sc q) (← r.expr inner i)))
    | .transferred q => pure (.transferred (← r.place sc q))
    | .deref k e => do
      let e ← r.expr sc e
      -- A loop of compile time repeats its body, and each copy has a place of its own.
      if sc.static || (← get).checking then pure (.deref k e) else heldPlaceOf e

end MojoGrimoire.Comptime
