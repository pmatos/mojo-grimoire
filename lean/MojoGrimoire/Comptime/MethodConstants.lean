import MojoGrimoire.Comptime.Apply
import MojoGrimoire.Comptime.OpenGetters
import MojoGrimoire.Parse.MethodValues

/-!
A method of a struct as a value of compile time: `comptime h = S.me`, or `S.me` as an argument in
brackets (#934).

At run time the name `S.me` is the function that calls the method with its arguments, the first the
receiver (`MojoGrimoire.Parse.methodValue`). A constant is that function too, declared as any other
function of the program, so a call of the constant and a bound such as `F: def(mut s: S) -> Int`
treat it as they treat a function. A method with parameters in brackets is one when these have
their values, `S.m[Int]`, in the running program too (#1597).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check

/-- The function that stands for the method that the struct `x` of the program has by the name `own`
(`methodValue`). The program then has the function. -/
def functionOfMethod (x own : Name) : M (Option Meaning) := do
  let out := (← get).out
  -- The struct's own declaration calls its type `Self`.
  let whole := { out with structs := out.structs.map fun sd => if sd.name != x then sd else
    { sd with methods := sd.methods.map (FunDecl.mapIn (Ty.substStructs [("Self", .struct x)]) id) } }
  let some fd := methodValue whole x own | return none
  let f := s!"{x}__{own}__method"
  unless (← get).out.funs.any (·.name == f) do
    modify fun st => { st with
      out := { st.out with
        funs := st.out.funs ++ [{ fd with name := f }]
        order := if st.checking then st.out.order ++ [.func st.out.funs.length] else st.out.order } }
  return some (.value (.place (.var f)) .unknown)

/-- The function that the name `m` after the type `t` is, when it is a method: the only one of its
name, with no parameters in brackets nor a computed `abi(…)`, and none of an `enum`. The program then has the function (`methodValue`). -/
def methodConstant? (r : Reader) (t : Meaning) (m : Name) : M (Option Meaning) := do
  let .type (.struct x) := t | return none
  -- A case of an `enum` is a value (#1810).
  if (casesOf? (← get).out (.struct x)).isSome then return none
  let some (s, _) := (← get).structs.lookup x | return none
  let some sd ← instanceDecl? x s | return none
  let [(_, k)] := sd.methods.zipIdx.filter (·.1.name == m) | return none
  if (signature? (← get).source (signatureKey (some s) m 0)).isSome then return none
  -- What a computed `abi(…)` names is known once the whole program is there (`withConventions`).
  if ((← get).source.decorators.lookup s!"{s}.{m}").any (·.any (·.name == abiDecorator)) then return none
  -- A check of the declarations has every method already.
  let own ← if (← get).checking then pure m else do
    -- The same method as that of a call by its name.
    callMethod r (some x) m
    pure (((← get).keptMethods.lookup (x, k)).getD m)
  functionOfMethod x own

/-- The methods of the name `m` that the struct `x` of the program has, each by its index and with its
parameters in brackets, when one of them has some. -/
def openMethods? (x m : Name) : M (Option (List (Nat × CtSig))) := do
  unless ← isOpenMethod m do return none
  let some (s, _) := (← get).structs.lookup (heldStruct x) | return none
  let some sd ← instanceDecl? (heldStruct x) s | return none
  let source := (← get).source
  let all := (sd.methods.zipIdx.filter (·.1.name == m)).zipIdx.map fun ((_, i), k) =>
    (i, (signature? source (signatureKey (some s) m k)).getD {})
  pure (if all.any fun (_, sig) => !sig.params.isEmpty then some all else none)

/-- The function that the place `p` is with the arguments `args` in brackets after it, when it names a
method with parameters after a type, `S.m[Int]`: the first of that name that they fit. -/
def methodApplied? (r : Reader) (sc : Scope) (p : Place) (args : List BracketArg) : M (Option Meaning) := do
  let .field q m := p | return none
  unless ← isOpenMethod m do return none
  let some (.type (.struct x)) ← r.known sc q | return none
  let some all ← openMethods? x m | return none
  let x := heldStruct x
  let s := (((← get).structs.lookup x).map (·.1)).getD x
  let around := (← envOf s).names ++ [("Self", Meaning.type ((← get).ownStruct x))]
  let one (c : Nat × CtSig) : M Meaning := do
    let whole (params : List (Name × Meaning)) : M Meaning := do
      let some v ← functionOfMethod x (← requestMethod r x c.1 params) | outside s!"the method `{m}` as a value"
      pure v
    rejectLeftPack sc c.2 args
    match ← boundTo r sc m c.2 (around, []) args whole with
    | .family .. => reject sc (.arityMismatch m c.2.params.length args.length)
    | v => pure v
  let others := if all.length > 1 then [none] else []
  some <$> firstOf (reject sc (.unknownAttribute x m)) (fun c => c.elim (reject sc (.ambiguousCall m)) one) (all.map some ++ others)

/-- The error of the place `p`, which is not called, when it names a method with parameters in brackets:
after a type one without brackets lacks them, after a value none is a value, and a type that lacks its own
parameters has no methods yet. -/
def openMethodError? (r : Reader) (sc : Scope) (p : Place) : M (Option CheckError) := do
  let (q, m, applied) := match p with
    | .field q m => (q, m, false)
    | .index (.field q m) _ => (q, m, true)
    | p => (p, "", false)
  unless m != "" && (← isOpenMethod m) do return none
  match ← r.known sc q with
  | some (.type (.struct x)) =>
    if applied then return none
    return (← openMethods? x m).map fun all => if all.length > 1 then .ambiguousCall m else .arityMismatch m 1 0
  | some (.family g ..) =>
    let sd ← sourceStruct? g
    return if sd.any (·.methods.any (·.name == m)) then some (.arityMismatch g 1 0) else none
  | none | some .dynamic | some (.held _) =>
    let some (.struct x) ← typeOf sc (.place (← r.place sc q)) | return none
    if ((findStruct (← get).out x).bind (·.fields.lookup m)).isSome then return none
    return (← openMethods? x m).map fun _ => .unsupportedBoundMethod m
  | _ => return none

/-- What the place `p` stands for in the running program when it names a method of a value, `x.m` or `x.m[2]`,
that the struct of the value holds only once something calls it: one with parameters in brackets, or one of a
struct with parameters. It is a name whose error depends on where it stands (`methodReference`), or what is wrong
with the brackets. No statement can write it (`writes`). -/
def uncalledReference? (r : Reader) (sc : Scope) (p : Place) (writes : Bool := false) : M (Option Expr) := do
  let some (q, m, i) := (match p with
    | .field q m => some (q, m, none)
    | .index (.field q m) i => some (q, m, some i)
    | _ => none) | return none
  let waits (st : State) (x : Option Name) : Nat := st.uncalled.countP fun (y, n, _) => n == m && x.all (· == y)
  unless q matches .deref .. || waits (← get) none > 0 || (← isOpenMethod m) do return none
  unless (← r.known sc q) matches none | some .dynamic | some (.held _) do return none
  let some (.struct x) ← typeOf sc (.place (← r.place sc q)) | return none
  if ((findStruct (← get).out x).bind (·.fields.lookup m)).isSome then return none
  let opened ← openMethods? x m
  let count := opened.elim (waits (← get) x) (·.length)
  if count == 0 then return none
  for i in (i.map fun i => (indices? i).getD [i]).getD [] do
    if let some why@(.unknownVariable _) ← r.wrong sc i then return some (← erroneous sc why)
  if writes then return some (← erroneous sc (.immutablePlace p))
  if i.isSome then
    if opened.isNone then return some (← erroneous sc (.arityMismatch m 0 1))
    if let some [(_, sig)] := opened then rejectLeftPack sc sig ((i.map indexArgs).getD [])
  pure (some (.funRef (methodReference (i.isSome || count == 1) (.struct x) m)))

/-- Rejects the place `p`, the value of a constant, when it is a method with parameters in brackets that
several declarations have. One that a single declaration has is not modelled. -/
def rejectOpenMethod (r : Reader) (sc : Scope) (p : Place) : M Unit := do
  match ← openMethodError? r sc p with
  | some (.arityMismatch m 1 0) => outside s!"the method `{m}` without its brackets as a constant"
  | some why => reject sc why
  | none => pure ()

end MojoGrimoire.Comptime
