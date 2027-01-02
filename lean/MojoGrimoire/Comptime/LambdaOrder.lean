import MojoGrimoire.Comptime.LambdaTypes
import MojoGrimoire.Comptime.OpenCalls
import MojoGrimoire.Comptime.ToldByDefaults

/-!
The types that a `lambda` without brackets leaves out where it is an argument of a call that one
declaration fits (#937, #2508).

They are those of the parameter that it fills, or of the function type that bounds the type of this. If
one names a parameter in brackets, the call must have told it by then: the brackets, the type of the receiver,
or the arguments and the default values of the parameters before this one
(`tests/sweep/closures-types/README.md`, point 10). A call that several declarations fit, and a `lambda`
with brackets of its own, are in `LambdaArguments`.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the `lambda` with the head `h` leaves out the type of a parameter or of its result. -/
def leavesOut (h : NestedHead) : Bool := h.result == .unknown || h.params.any (·.ty == .unknown)

/-- The `lambda` `e` with what it leaves out as the function type `t`, which is
expected of it, gives it: the types of its parameters, that of its result, and what it may raise. One that
writes all its types says itself what it raises. A result that is a reference or `None` is no type for its value. -/
def withLeftOut (t : Ty) (e : Expr) : Expr :=
  match e.lambda?, t with
  | some (h, body), .fn all result _ =>
    let ps := all.unraised.toList
    if ps.length != h.params.length || !leavesOut h then e else
    let typed (p : Param) (q : Option Name × Conv × Ty) : Param :=
      if p.ty == .unknown then { p with conv := q.2.1, ty := q.2.2 } else p
    let asGiven := h.result != .unknown || result == .noneType || (referenceResult? result).isSome
    let raises := Raising.ofFnTy t
    lambdaExpr { h with
      params := List.zipWith typed h.params ps
      result := if asGiven then h.result else result
      raises := if h.raises == .none && raises.written then raises else h.raises } body
  | _, _ => e

/-- A declaration that a call may run: its name in `Program.defaults`, its parameters, those in brackets
that the call has to give, the scope around it, and what the call has of these before its arguments. -/
structure MayRun where
  key : Name
  params : List Param
  sig : CtSig := {}
  own : Scope
  start : Start := ([], [])
  brackets : List BracketArg := []

/-- The scope around `c` once its parameters in brackets have the values `known`: `Self` has them too. -/
def MayRun.scope (c : MayRun) (known : List (Name × Meaning)) : Scope :=
  let names := c.own.names.map fun
    | ("Self", .family g given closed) =>
      ("Self", .family g (known.filter (fun (x, _) => (given.lookup x).isNone) ++ given) (closed.filter fun x => (known.lookup x).isNone))
    | m => m
  { c.own with names := known ++ names, static := true }

/-- What a call of `c` has told of its parameters in brackets when it comes to the next argument: `before`
are the parameters before that, each with its argument, or none where it takes its default value. -/
def toldBefore (r : Reader) (sc : Scope) (c : MayRun) (before : List (Param × Option Expr)) : M (List (Name × Meaning)) := do
  let bound ← givenValues r sc c.key c.sig c.own.names c.brackets c.start
  let own := c.scope bound
  let left := c.sig.params.filter fun p => (bound.lookup p.name).isNone
  let f ← toldInOrder r sc own c.key c.own.names before (.of left bound)
  pure ((← throughBounds r own c.sig bound f).got ++ bound)

/-- The error of a call of `c` with an argument that needs a parameter in brackets which `before`, the
parameters before it with their arguments, have not told: that of the first of these arguments
that has one or that does not tell its own type, and else that of the argument itself. `known` are the parameters that are told. -/
def untold (r : Reader) (sc : Scope) (c : MayRun) (known : List (Name × Meaning)) (before : List (Param × Option Expr)) :
    M CheckError := do
  for (q, e) in before do
    let some e := e | continue
    -- `[]` has no type by itself, which is no error of its own.
    if let some why := (← r.wrong sc e).filter (!· matches .invalidType _) then return why
    if c.sig.params.any fun x => (known.lookup x.name).isNone && mentions x.name (Print.tyText q.ty) then
      return .typeMismatch q.ty .unknown
  return .invalidType .unknown

/-- The function type `t` that is expected of the `lambda` with the head `h`, where each type that this leaves
out is what it stands for once the call of `c` has `before`, the parameters before this one with their arguments. One
that names a parameter in brackets which these do not tell is an error, but for the type of the errors, `Never` then. -/
def expectedTypes (r : Reader) (sc : Scope) (c : MayRun) (before : M (List (Param × Option Expr))) (h : NestedHead) (t : Ty) : M Ty := do
  let .fn all result effect := t | return t
  let ps := all.unraised.toList
  if ps.length != h.params.length then return t
  let names (u : Ty) (x : Name) : Bool := mentions x (Print.tyText u)
  let isOpen (u : Ty) : Bool := c.sig.params.any (names u ·.name) || names u "Self"
  let left := (h.params.zip ps).map fun (p, q) => p.ty == .unknown && isOpen q.2.2
  let leavesResult := h.result == .unknown && isOpen result
  let raised := all.raised
  if !leavesResult && !left.contains true && !raised.any isOpen then return t
  let before ← before
  let known ← toldBefore r sc c before
  let unknown (u : Ty) : Bool := c.sig.params.any fun q => names u q.name && (known.lookup q.name).isNone
  let own := c.scope known
  let read (u : Ty) : M Ty := do
    if unknown u then reject sc (← untold r sc c known before)
    r.ty own u
  let ps ← (ps.zip left).mapM fun ((x, conv, u), left) => return (x, conv, ← if left then read u else pure u)
  let result ← if leavesResult then read result else pure result
  let ps := FnParams.ofList ps
  match raised with
  | none => return .fn ps result effect
  | some u => return .fn (ps.raising (← if unknown u then pure neverType else r.ty own u)) result effect

/-- The arguments `args` of a call that may run one of `callees`, where each `lambda` without brackets
has the types that the parameter that it is for gives it, if the arguments fill one of them only. -/
def lambdasInOrder (r : Reader) (sc : Scope) (callees : M (List MayRun)) (args : List Expr) : M (List Expr) := do
  let left? (e : Expr) : Option NestedHead := ((splitKeyword e).2.lambda?.map (·.1)).filter fun h => leavesOut h && h.brackets.isEmpty
  if !args.any (left? · |>.isSome) then return args
  let source := (← get).source
  let names := args.map (splitKeyword · |>.1)
  let fitting := (← callees).filterMap fun c =>
    let params := spreadKeywords names (spreadFormals names (formalParams source c.key c.params))
    (bindArgs (params.map (·.2)) names).toOption.map fun places => (c, (params.map (·.1)).zip places)
  let [(c, taken)] := fitting | return args
  let mut args := args
  let mut before : List (Param × Option Expr) := []
  for (p, i) in taken do
    let some (i, a) := i.bind fun i => (args[i]?).map (i, ·) | before := before ++ [(p, none)]
    let (x, e) := splitKeyword a
    let mut e := e
    if let some h := left? e then
      let read := before.mapM fun (q, e) => return (q, ← e.mapM (r.expr sc))
      e := withLeftOut (← expectedTypes r sc c read h ((boundType source c.sig p.ty).getD p.ty)) e
      args := args.set i (x.elim e (keywordArg · e))
    before := before ++ [(p, some e)]
  return args

/-- The declarations that a call of `g` with `brackets` may run, where `start` says what it had before. -/
def mayRun (g : Name) (brackets : List BracketArg := []) (start : Start := ([], [])) : M (List MayRun) := do
  let source := (← get).source
  match ← sourceStruct? g with
  | some sd =>
    let sig := (signature? source g).getD {}
    let inits := initSignatures source sd
    pure <| (initParams sd).map fun (key, params) =>
      let more := ((inits.zipIdx.find? fun (_, i) => overloadName (g ++ ".__init__") i == key).map (·.1.2.params)).getD []
      { key, params, sig := { sig with params := sig.params ++ more }, own := structScope g, start, brackets }
  | none => do
    let own : Scope := { names := (← envOf g).names, within := declScope g }
    pure ((← candidates g).zipIdx.map fun ((_, fd, sig), k) => { key := overloadName g k, params := fd.params, sig, own, start, brackets })

/-- The methods named `m` that a call of `p` with `brackets` may run: those of the type of `p`, if this is a struct of
the program, and else all of that name. -/
def methodsMayRun (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets : List BracketArg) : M (List MayRun) := do
  let source := (← get).source
  let of (sd : StructDecl) (own : Scope) (start : Start) (type : Bool) (open_ : List CtParam) : List MayRun :=
    ((sd.methods.zipIdx.filter (·.1.name == m)).zipIdx.map fun ((fd, i), k) =>
      let sig := (signature? source (signatureKey (some sd.name) m k)).getD {}
      { key := sd.name ++ "." ++ overloadName m k, params := if type || sd.staticAt i then fd.params else fd.params.drop 1
        sig := { sig with params := sig.params ++ open_ }, own, start, brackets })
  let every := source.structs.flatMap fun sd => of sd (structScope sd.name) ([], []) false ((signature? source sd.name).getD {}).params
  if !source.structs.any (·.methods.any (·.name == m)) then return []
  let (t, type) ← match ← receiverMeaning r sc p with
    | some (.family s given closed) =>
      let some sd ← sourceStruct? s | return every
      return of sd (structScope s) (given, closed) true ((signature? source s).getD {}).params
    | some (.type t) => pure (some t, true)
    | _ => pure (← typeOf sc (.place (← r.place sc p)), false)
  let some (.struct x) := t | return every
  let x := heldStruct x
  let some (s, _) := (← get).structs.lookup x | return every
  let some sd ← instanceDecl? x s | return every
  let names := (← envOf s).names ++ [("Self", Meaning.type ((← get).ownStruct x))]
  return of sd { names, within := declScope s } ([], []) type []

end MojoGrimoire.Comptime
