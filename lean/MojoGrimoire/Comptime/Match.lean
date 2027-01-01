import MojoGrimoire.Comptime.Opened
import MojoGrimoire.Comptime.VectorTypes
import MojoGrimoire.Core.StaticTuple
import MojoGrimoire.Parse.IteratorValues
import MojoGrimoire.Parse.TupleTypes
import MojoGrimoire.Parse.TypeConstants
import MojoGrimoire.Core.Tuple

/-!
What the type of an argument tells of the parameters in brackets that the
type of its parameter names.

Nothing is solved: `Array[T, n]` as the type of an argument gives `n`, and
`P[n + 1]` gives none (`tests/sweep/comptime-params/README.md`). A constant
stands for its value: with `comptime Q[k: Int] = P[k, k]`, a `P[3, 3]` tells
the `n` of `Q[n]` (`tests/sweep/open-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What inference knows: the parameters that are open, and the values found
for them, with the declarations `params` of these. An argument tells the number of lanes of its type only to a
parameter that `SIMDLength` bounds, and it is a `misfit` when its number of lanes stays open after it. `hidden` are the bounds
of the type of a parameter's argument that the argument has not (`hiddenBounds`). `held` are the parameters whose argument is a
place that holds a function (`holdsThinFunction`). `filled` are the types of the parameters that the arguments
fill. `bound` are the values of the parameters that the call has given already. -/
structure Found where
  names : List Name
  bound : List (Name × Meaning) := []
  params : List CtParam := []
  misfit : Bool := false
  hidden : List (Name × List Name) := []
  held : List Name := []
  filled : List Ty := []
  got : List (Name × Meaning) := []

/-- Nothing found yet for the parameters `params`, where the call has given `bound` already. -/
def Found.of (params : List CtParam) (bound : List (Name × Meaning) := []) : Found :=
  { names := params.map (·.name), bound, params }

/-- Whether the open parameter `x` is a number of lanes. -/
def Found.isLength (f : Found) (x : Name) : Bool := f.params.any fun p => p.name == x && p.bounds == ["SIMDLength"]

/-- What `Found.hidden` holds for an argument that is a function in a variable, or a
second function for one parameter: such a value has a function type, and no
function trait (#1918). -/
def heldFunction : Name := "$function"

/-- `m` as the value of the parameter `x`, unless it is not open or has one. The type of
the elements of `[]` is none. -/
def Found.add (f : Found) (x : Name) (m : Meaning) : Found :=
  if f.names.contains x && (f.got.lookup x).isNone && !(m matches .type .unknown) then { f with got := f.got ++ [(x, m)] } else f

/-- `t` as the type of one more argument for `*a: *x`, unless `x` is not open. -/
def Found.addToPack (f : Found) (x : Name) (t : Ty) : Found :=
  if !f.names.contains x then f else
  let ts := match f.got.lookup x with
    | some (.types _ ts _) => ts
    | _ => []
  { f with got := f.got.filter (·.1 != x) ++ [(x, .types x (ts ++ [t]) [])] }

/-- What a function whose parameters have the types `us` tells of `Ts` where one with those of the types `ps` is
expected, `def(*a: *Ts)`: the types of all from there on, unless arguments of the call give them. -/
def Found.addFunctionPack (f : Found) (ps us : List Ty) : Found :=
  match ps.findIdx? (packTyName? · |>.isSome) with
  | none => f
  | some i => match ps[i]?.bind packTyName? with
    | some x => if f.filled.contains (packTy x) then f else (us.drop i).foldl (fun f t => f.addToPack x t) f
    | none => f

/-- The parameter that the name `x` in the type of an argument is: `n`, or
`Self.n` in a struct. -/
def paramName (x : Name) : Name := ((x.dropPrefix? "Self.").map (·.toString)).getD x

/-- Whether the text `s` of a type names the parameter `x`. -/
def mentions (x s : Name) : Bool :=
  (s.splitToList fun c => !(c.isAlphanum || c == '_')).contains x

/-- The name of a constant with parameters as an open type (`Meaning.family`). -/
def constantKey (c : CtConst) : Name := c.owner.elim c.name (· ++ "." ++ c.name)

/-- The constant of the program `p` that the key `g` names. -/
def constantAt? (p : Program) (g : Name) : Option CtConst := p.constants.find? (constantKey · == g)

/-- The parameters in brackets of the struct, the function or the constant
`g` of the program `p`. -/
def parametersOf (p : Program) (g : Name) : CtSig :=
  (signature? p g).getD <| ((constantAt? p g).map (·.sig)).getD { params := (libraryParams? p g).getD [] }

/-- The struct, the function or the constant that the type named `s` applies,
in the scope `sc`, with what its parameters are given: the values that a
constant on the way has given them, and the expressions in the brackets of
`s`. -/
def appliedOf (r : Reader) (sc : Scope) (s : Name) :
    M (Option (Name × CtSig × List (Name × Meaning) × List (Name × Expr))) := do
  let (h, lists) := splitText s
  if lists.isEmpty && h != "Self" then return none
  let st ← get
  let .ok (some (.family g given closed), _) := (r.known { sc with static := true } (.var h)).run st | return none
  let sig := parametersOf st.source g
  if h == "Self" && lists.isEmpty then
    return some (g, sig, given, sig.params.map fun q => (q.name, .place (.var q.name)))
  let mut left := sig.params.filter fun q => (given.lookup q.name).isNone && !closed.contains q.name
  let mut pairs : List (Name × Expr) := []
  for args in lists do
    let .ok taken := assignArgs g left args | return none
    pairs := pairs ++ taken.filterMap fun (q, es) => match q.kind, es with
      | _, [] => none
      | .variadic, [.call "$spread" _] => es.head?.map (q.name, ·)
      | .variadic, es => some (q.name, .call "$slots" es)
      | _, e :: _ => some (q.name, e)
    let open_ := leftOpen left args
    left := left.filter (open_.contains ·.name)
  return some (g, sig, given, pairs)

/-- The arguments of the generic type `g` in the type `u`, if it applies `g`. -/
def writtenArguments (g : Name) (u : Ty) : List Ty :=
  match writtenTy u with
  | .fn us r _ => if appliedGeneric? r == some g then us.toList.map (·.2.2) else []
  | _ => []

/-- The values of the parameters in brackets of the struct that `names` have as `Self`, each as `Self.x`. -/
def selfParameters (st : State) (names : List (Name × Meaning)) : List (Name × Meaning) :=
  match names.lookup "Self" with
  | some (.type (.struct i)) => ((st.structs.lookup (heldStruct i)).elim [] (·.2)).map fun (x, m) => ("Self." ++ x, m)
  | _ => []

/-- The values that the type `u` has for the parameters of the declaration
`g`, a struct of the program or a generic type of the library, if it is of
that. -/
def valuesOf (st : State) (g : Name) (u : Ty) : Option (List (Name × Meaning)) :=
  let library (values : List Meaning) := (libraryParams? st.source g).map fun ps => (ps.map (·.name)).zip values
  let meaning (t : Ty) : Meaning := ((typeNumber? t).map fun k => .value (st.sizeValue k) .int).getD (.type t)
  match g, u with
  | "List", .list t => library [.type t]
  | "Array", .array t n => library [.type t, .value (st.sizeValue n) .int]
  | "Scalar", .num v => library [.value (st.dtypeOf v) dtypeTy]
  | "SIMD", u => u.vector?.bind fun v =>
    library [.value (st.dtypeOf v.lane) dtypeTy, .value (st.sizeValue v.length) lengthTy]
  | g, .struct i => match st.structs.lookup (heldStruct i), writtenArguments g u with
    | some (s, params), _ => if g == s then some (params.map fun (x, m) => (x, st.settled i m)) else none
    | none, [] => none
    | none, ts => library (ts.map meaning)
  | g, .fn us r _ => do
    guard (appliedGeneric? r == some g)
    library (us.toList.map fun (_, _, t) => meaning t)
  | _, _ => none

/-- The generic type of the library that `t` applies, if it is one of
`openLibrary` and no type of numbers or vectors. -/
def genericIn? (t : Ty) : Option Name := do
  let g ← match t with
    | .list _ => some "List"
    | .array .. => some "Array"
    | .struct s => genericOf? s
    | .fn _ r _ => appliedGeneric? r
    | _ => none
  guard ((openLibrary.lookup g).isSome && !isSimdName g)
  pure g

/-- Whether `t` applies `Deque` or `LinkedList`, to which a literal of a list
converts. -/
def isSequence (t : Ty) : Bool := (genericIn? t).any ["Deque", "LinkedList"].contains

/-- The types of the elements of the tuple type `t`, or those that a variant type names, if it is one. -/
def tupleParts? (prog : Program) (t : Ty) : Option (List Ty) :=
  match t with
  | .struct i => if isTupleName i || isVariantName i then (appliedArguments prog i).map (·.map (openedTy i)) else none
  | .fn ps g _ => if (appliedGeneric? g).any packedGenerics.contains then some (ps.toList.map (·.2.2)) else none
  | _ => none

/-- The type of the iterator over a value of the library's type `t`, one that takes the
elements out if the iterator has the value for its own (`owned`). -/
def iteratorType? (prog : Program) (t : Ty) (owned : Bool) : Option Ty := do
  let declared := (((Ty.structNames t).map heldStruct).filter isAppliedName).foldl (declareTuple [] 64) prog
  let x := "$walked"
  let env : TyEnv := { vars := [(x, t)], resolved := {} }
  let e := if owned then Expr.call givenArgument [.transfer (.var x)] else .place (.var x)
  return (← env.iteratorOver declared (!owned) t e).2

/-- What the parameter `k` of the generic type of the library that `t` applies
is, or the type of the pointer that a list keeps its elements by, or a flag of the
type (#1224). A deque starts with room for 64 elements. The `Element` of an iterator of the
library is the type of what it gives, and the `IteratorType` of what a loop walks that of
its iterator. -/
def libraryMember? (st : State) (t : Ty) (k : Name) : Option Meaning := do
  if let .list u := t then if k == "_PointerType" then return .type (elementPointer u)
  match t, k with
  | .listIter u (.pointer ..), "T" => return .type u
  | .listIter _ (.pointer .changing _), "mut" => return .value (.bool true) .bool
  | .listIter _ (.pointer .reading _), "mut" => return .value (.bool false) .bool
  | _, _ => pure ()
  if let .listIter u (.view _) := t then if k == "T" then return .type u
  if k == "Element" && (isIteratorTy t || (rangeType? t).isSome) then
    let declared := (((Ty.structNames t).map heldStruct).filter isAppliedName).foldl (declareTuple [] 64) st.out
    if let some u := iteratorElem? declared t then return .type u
  if k == "IteratorType" || k == "IteratorOwnedType" then
    if let some u := iteratorType? st.out t (k == "IteratorOwnedType") then return .type u
  if k == "device_type" && t matches .array .. then return .type t
  if k == "Ts" then if let some ts := tupleParts? st.out t then return .types k ts []
  if k == "default_capacity" && genericIn? t == some "Deque" then return .value (.int 64) .int
  if Check.triviallyFlags.contains k then
    return .value (.bool (← triviallyFlag st.out k (st.out.structs.length + 20) t)) .bool
  (← valuesOf st (← genericIn? t) t).lookup k

/-- The owner of memory, such as `ArcPointer` (#1822), that the type named `s` applies, with the types
in its brackets. -/
def ownerArguments? (prog : Program) (s : Name) : Option (Name × List Ty) := do
  let g ← genericOf? s
  guard (importedOwners.contains g)
  pure (g, ← appliedArguments prog s)

mutual
/-- Compares the type `p` of a parameter of a call, in the scope `sc` of its
declaration, with the type `u` of its argument, and gives what this tells of
the open parameters. -/
def matchTy (r : Reader) (sc : Scope) : Nat → Ty → Ty → Found → M Found
  | 0, _, _, f => pure f
  | n + 1, p, u, f => do
    let st ← get
    match p, u with
    | .list p, .list u => matchTy r sc n p u f
    | .listIter p _, .listIter u _ => matchTy r sc n p u f
    -- A list or an array converts to a view of its elements.
    | .listIter p (.view _), .list u | .listIter p (.view _), .array u _
    | .listIter p (.held ..), .list u | .listIter p (.held ..), .array u _ => matchTy r sc n p u f
    | .array p k, .array u k' => if k == k' then matchTy r sc n p u f else pure f
    | .struct s, u =>
      if f.names.contains (paramName s) then
        return f.add (paramName s) (((typeNumber? u).map fun k => .value (st.sizeValue k) .int).getD (.type (settledTy u)))
      match nameParts (heldStruct s), u with
      | some ("Array", [.brackets [(_, t), (_, k)]]), .array u k' =>
        matchArg r sc n k (.value (st.sizeValue k') .int) (← matchArg r sc n t (.type u) f)
      | some ("StaticTuple", [.brackets [(_, t), (_, k)]]), u => match writtenArguments "StaticTuple" u with
        | [t', k'] => do
          matchArg r sc n k (.value (st.sizeValue ((typeNumber? k').getD 0)) .int) (← matchArg r sc n t (.type t') f)
        | _ => pure f
      | some ("IndexList", [.brackets [(_, k)]]), u | some ("BitSet", [.brackets [(_, k)]]), u =>
        match writtenArguments (if s.startsWith "BitSet" then "BitSet" else "IndexList") u with
        | [k'] => matchArg r sc n k (.value (st.sizeValue ((typeNumber? k').getD 0)) .int) f
        | _ => pure f
      | some ("SIMD", [.brackets [(_, t), (_, k)]]), u => do
        let x := match k with
          | .place (.var x) => paramName x
          | .place (.field (.var "Self") x) => x
          | _ => ""
        let lane (v : VectorTy) := ((dtypeName? t).bind NumTy.ofDType?).all (· == v.lane)
        let f ← match u.vector? with
          | some v => do
            let f ← matchArg r sc n t (.value (st.dtypeOf v.lane) dtypeTy) f
            pure (if f.isLength x && lane v then f.add x (.value (st.sizeValue v.length) lengthTy) else f)
          | none => pure f
        let text := Print.exprText 0 k
        pure (if f.names.any fun x => mentions x text && (f.got.lookup x).isNone then { f with misfit := true } else f)
      | some ("Scalar", [.brackets [(_, t)]]), .num v => matchArg r sc n t (.value (st.dtypeOf v) dtypeTy) f
      | _, u => do
        if let some (g, ps) := ownerArguments? st.out s then
          let us := match u with | .struct i => ownerArguments? st.out i | _ => none
          return ← matchAll r sc n ps ((us.filter (·.1 == g)).map (·.2) |>.getD []) f
        let some (g, sig, given, pairs) ← appliedOf r sc (heldStruct s) | return f
        let through (values : List (Name × Meaning)) := pairs.foldlM (init := f) fun f (q, e) =>
          match values.lookup q with
          | some m => matchArg r sc n e m f
          | none => pure f
        if let some values := valuesOf st g u then return ← through values
        -- A constant with parameters: its value tells what they are.
        let some t := (constantAt? st.source g).bind (·.value) |>.bind writtenType? | return f
        through (← matchTy r { sc with names := given } n t u (.of sig.params)).got
    | .fn ps g _, .struct i =>
      if (appliedGeneric? g).isNone then pure f else
      if let some x := packedTypes? p then
        pure (((tupleParts? st.out u).map fun us => f.add (paramName x) (.types x (us.map settledTy) [])).getD f) else
      -- What a tuple or an optional value holds may name origins (#1822).
      if holdsPointer (.struct i) then
        let same := isTupleName i && appliedGeneric? g == some "Tuple" || isOptionalName i && appliedGeneric? g == some "Optional"
        let us := ((appliedArguments st.out i).getD []).map (openedTy i)
        if same then matchAll r sc n (ps.toList.map (·.2.2)) us f else pure f
      else match writtenTy (.struct i) with
      | .fn us g' _ =>
        if g == g' then matchAll r sc n (ps.toList.map (·.2.2)) (us.toList.map (·.2.2)) f else pure f
      | _ => match ownerArguments? st.out i with
        | some (g', us) => if appliedGeneric? g == some g' then matchAll r sc n (ps.toList.map (·.2.2)) us f else pure f
        | none => pure f
    | .fn ps g _, .fn us g' _ => do
      if let some x := packedTypes? p then
        return ((tupleParts? st.out u).map fun us => f.add (paramName x) (.types x (us.map settledTy) [])).getD f
      let (ps', us') := (ps.toList.map (·.2.2), us.toList.map (·.2.2))
      let f ← matchAll r sc n (ps'.takeWhile (packTyName? · |>.isNone)) us' f
      let f := f.addFunctionPack ps' us'
      let f ← ps.raised.elim (pure f) (matchTy r sc n · (Raising.ofFnTy u).errors f)
      matchTy r sc n g g' f
    | _, _ => pure f

/-- Compares types in pairs (`matchTy`). -/
def matchAll (r : Reader) (sc : Scope) : Nat → List Ty → List Ty → Found → M Found
  | 0, _, _, f => pure f
  | n + 1, p :: ps, u :: us, f => do matchAll r sc n ps us (← matchTy r sc n p u f)
  | _, _, _, f => pure f

/-- Compares an argument in brackets in the type of a parameter with the
value `m` that it has in the type of the argument. -/
def matchArg (r : Reader) (sc : Scope) : Nat → Expr → Meaning → Found → M Found
  | 0, _, _, f => pure f
  | n + 1, e, m, f => do
    let st ← get
    match e, m with
    | .place (.var x), m =>
      match m, nameParts x with
      | .type u, some _ => matchTy r sc n (.struct x) u f
      | _, _ => pure (f.add x m)
    | .place (.field (.var "Self") x), m => pure (f.add x m)
    -- `S[*ns]`: all the values or types of a parameter that takes any number.
    | .call "$spread" [.place (.var x)], m => pure (f.add x m)
    -- `S[a, 2]`: one argument for each of them.
    | .call "$slots" es, m =>
      let ms : List Meaning := match m with
        | .types _ ts _ => ts.map .type
        | .value (.list (.array t _) vs) .unknown => vs.map (.value · t)
        | _ => []
      if ms.length != es.length then pure f else (es.zip ms).foldlM (init := f) fun f (e, m) => matchArg r sc n e m f
    | .place (.index (.var "Scalar") t), .type (.num v) => matchArg r sc n t (.value (st.dtypeOf v) dtypeTy) f
    | e, .type u => match writtenType? e with
      | some t => matchTy r sc n t u f
      | none => pure f
    | _, _ => pure f
end

/-- Whether `x` is the name of a parameter that a type leaves open
(`openTy`). -/
def isOpened (x : Name) : Bool := x.startsWith "_" && (x.toList[1]?).any (·.isDigit)

/-- Whether the type `t` leaves a parameter of its own open that has a default
value (`defaultedLibrary`), for a function with the parameters `ps`. -/
def opensDefault (ps : List CtParam) (t : Ty) : Bool :=
  ps.any fun q => isOpened q.name && q.name.endsWith "__" && mentions q.name (Print.tyText t)

/-- The types of the arguments of `fd` in one form for all that say the same:
`f(x: P)`, `f(x: P[_, _])` and `f[k: Int, j: Int](x: P[k, j])` have one
signature. `none` where no type applies a declaration with parameters. -/
def signatureShape (r : Reader) (fd : FunDecl) (sig : CtSig) : M (Option (List String)) := do
  let own := sig.params.map (·.name)
  let mut seen : List Name := []
  let mut texts : List String := []
  let mut applies := false
  for a in fd.params do
    let mut text := Print.tyText a.ty
    if own.any fun x => isOpened x && mentions x text then applies := true
    if let .struct s := a.ty then
      if let some (g, sig', given, pairs) ← appliedOf r { within := declScope fd.name } s then
        applies := true
        let table := (← get).table
        text := g ++ "; " ++ "; ".intercalate (sig'.params.map fun q => match given.lookup q.name, pairs.lookup q.name with
          | some m, _ => meaningText table m
          | none, some e => Print.exprText 0 e
          | none, none => q.name)
    for x in text.splitToList fun c => !(c.isAlphanum || c == '_') do
      if own.contains x && !seen.contains x then seen := seen ++ [x]
    let order := seen
    let form := renamedWords (fun x => if order.contains x then s!"#{order.idxOf x}" else x) text
    texts := texts ++ [if opensDefault sig.params a.ty then form ++ ", ..." else form]
  pure (if applies then some texts else none)

end MojoGrimoire.Comptime
