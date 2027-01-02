import MojoGrimoire.Comptime.FunctionTraits
import MojoGrimoire.Comptime.OpenTypes
import MojoGrimoire.Comptime.Match
import MojoGrimoire.Comptime.Members
import MojoGrimoire.Parse.WriteTo

/-!
The types that a `lambda` takes from the function type that is expected of it (#937), also as
the default value of a parameter (#2504, `tests/sweep/lambda-forms-defaults/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the `lambda` with the head `h` leaves out the type of a parameter. -/
def isUntyped (h : NestedHead) : Bool :=
  h.params.any (·.ty == .unknown) || h.brackets.any fun p => p.ty == .unknown && p.bounds.isEmpty

/-- Whether `e` is a `lambda` that leaves out the type of a parameter, or a conditional value or a
list that holds one. -/
def leavesTypes : Expr → Bool
  | .call "$if" [_, a, b] => leavesTypes a || leavesTypes b
  | .list _ es => es.attach.any fun ⟨e, _⟩ => leavesTypes e
  | e => e.lambda?.any fun (h, _) => isUntyped h

/-- Whether the expression `e` names `x`, also in a type that a `lambda` writes. -/
def usesName (x : Name) (e : Expr) : Bool :=
  Expr.names x e || e.lambda?.any fun (h, _) =>
    (h.result :: h.raises.type :: h.params.map (·.ty)).any (Print.tyText · |> mentions x)

/-- The function type that the constant `k` of the file of `p` names, itself, through another constant or beside
other traits, if it names one. -/
def functionConstant? (p : Program) (k : Name) : Option Ty := go 100 k
where
  go : Nat → Name → Option Ty
    | 0, _ => none
    | n + 1, k => do
      let c ← p.constants.find? fun c => c.owner.isNone && c.name == k && c.sig.params.isEmpty
      match ← c.value with
      | .call "$type" [.list t@(.fn ..) []] => some t
      | .call "$type" [.list (.struct x) []] | .place (.var x) => traitType? x <|> go n x
      | _ => ((traitsIn p 100 (.place (.var k))).getD []).findSome? traitType?

/-- The type `t` of a parameter of a declaration with the parameters in brackets `sig`, with the function types that
constants in it name in place of their names (D-0042). -/
def withNamedFunctions (p : Program) (sig : CtSig) (t : Ty) : Ty :=
  let named := ((Ty.structNames t).filter fun x => !sig.params.any (·.name == x)).filterMap fun x => (functionConstant? p x).map (x, ·)
  if named.isEmpty then t else Ty.substStructs named t

/-- The `lambda` `e` with what the function type `t`, which is expected of it, gives: the types and
the conventions of its parameters, its result and what it raises, each where the `lambda` leaves it
out. A result that names one of `unknown` gives none. It gives nothing to one with another number of
parameters, or with another convention where the type is left out. -/
def withTypes (t : Ty) (e : Expr) (unknown : List Name := []) : Expr :=
  match e, t with
  | .call "$if" [c, a, b], t => .call condCall [c, withTypes t a unknown, withTypes t b unknown]
  | .list u es, .list t | .list u es, .array t _ => .list u (es.attach.map fun ⟨e, _⟩ => withTypes t e unknown)
  | e, t =>
  match e.lambda?, t with
  | some (h, body), .fn ps r _ =>
    if (appliedGeneric? r).isSome then e else
    let ps : List (Option Name × Conv × Ty) := ps.toList
    let other (p : Param) (q : Option Name × Conv × Ty) : Bool := p.ty == .unknown && p.conv != .read && p.conv != q.2.1
    if ps.length != h.params.length || (h.params.zip ps).any fun (p, q) => other p q then e else
    let typed (p : Param) (q : Option Name × Conv × Ty) : Param :=
      if p.ty == .unknown then { p with conv := q.2.1, ty := q.2.2 } else p
    let given := !unknown.any fun x => Print.tyText r |> mentions x
    lambdaExpr { h with
      params := List.zipWith typed h.params ps
      result := if h.result == .unknown && given then r else h.result
      raises := if h.raises == .none then .ofFnTy t else h.raises } body
  | _, _ => e

/-- The type `t` with the names that `names` gives in place of others, also inside its texts, and with the
types `types` for the names that they have. -/
def withNames (names : List (Name × String)) (t : Ty) (types : List (Name × Ty) := []) : Ty :=
  Ty.substStructs ((Ty.structNames t).map fun x => (x, (types.lookup x).getD (.struct (renameTypes names [] x.toList)))) t

/-- The `lambda` `e` with what the function type with the text `k`, which has parameters in brackets,
gives (#2504): also the types and the bounds of these, by position, whatever their names. It gives
nothing to one with other parameters in brackets. -/
def withOpenTypes (k : Name) (e : Expr) (around : List (Name × Meaning) := []) : Expr := Option.getD (dflt := e) do
  let (sig, _, t) ← openFunction? k
  let (h, body) ← e.lambda?
  let many (p : CtParam) : Bool := p.kind == .variadic
  guard (h.brackets.length == sig.params.length && (h.brackets.zip sig.params).all fun (p, q) => many p == many q)
  -- A type that is written may name none of its parameters whose kind is left out.
  let bare := (h.brackets.filter fun p => p.ty == .unknown && p.bounds.isEmpty).map (·.name)
  guard (!h.params.any fun p => p.ty != .unknown && bare.any (mentions · (Print.tyText p.ty)))
  let types := around.filterMap fun (x, m) => match m with
    | .type u => if sig.params.any (·.name == x) then none else some (x, u)
    | _ => none
  let names := (sig.params.zip h.brackets).map (fun (q, p) => (q.name, p.name)) ++ types.map fun (x, u) => (x, Print.tyText u)
  let typed (p q : CtParam) : CtParam := if p.ty != .unknown || !p.bounds.isEmpty then p else
    { p with ty := withNames names q.ty types, bounds := q.bounds.map fun k => renameTypes names [] k.toList }
  some (withTypes (withNames names t types) (lambdaExpr { h with brackets := List.zipWith typed h.brackets sig.params } body))

/-- The text of the function type with parameters in brackets that the type `t` of a parameter of a
declaration with the signature `sig` is, or that bounds it. -/
def openText? (sig : CtSig) (t : Ty) : Option Name :=
  match t with
  | .struct x => if isOpenFunction x then some x else do
    if let some ks := someBounds? x then return ← ks.find? isOpenFunction
    (← sig.params.find? fun q => q.name == paramName x).bounds.find? isOpenFunction
  | _ => none

/-- The function type that bounds the parameter in brackets of `sig` that the
type `t` is, if one does, also by the name of a constant (D-0042). -/
def boundType (p : Program) (sig : CtSig) (t : Ty) : Option Ty :=
  let read (ks : List Name) : Option Ty := ks.findSome? fun k => traitType? k <|> functionConstant? p k
  match t with
  | .struct x => do
    if let some ks := someBounds? x then return ← read ks
    let q ← sig.params.find? fun q => q.name == paramName x
    read q.bounds
  | _ => none

/-- The default value `e` of a parameter of the type `t` of a declaration with the parameters in
brackets `sig`. A `lambda` in it, also in one branch of a conditional value, has the types that the
declaration gives it. -/
def typedDefault (p : Program) (sig : CtSig) (t : Ty) (e : Expr) : Expr :=
  if !leavesTypes e then e else
  if let some k := openText? sig t then withOpenTypes k e else
  withTypes ((boundType p sig t).getD (withNamedFunctions p sig t)) e

/-- The default values `ds` of the parameters `ps` of such a declaration. -/
def typedDefaults (p : Program) (sig : CtSig) (ps : List Param) (ds : List (Name × Expr)) : List (Name × Expr) :=
  ds.map fun (x, e) => (x, ((ps.find? (·.name == x)).map fun q => typedDefault p sig q.ty e).getD e)

/-- The parameters in brackets `sig` with the types of the `lambda`s among their default values. -/
def typedSig (p : Program) (sig : CtSig) : CtSig :=
  { sig with params := sig.params.map fun q => { q with default := q.default.map fun e =>
      match q.bounds with
      | [k] => typedDefault p sig (.struct k) e
      | _ => typedDefault p sig q.ty e } }

/-- The head `h` with the types of the `lambda`s among its default values. -/
def typedHead (p : Program) (h : NestedHead) : NestedHead :=
  { h with brackets := (typedSig p h.sig).params, defaults := typedDefaults p h.sig h.params h.defaults }

/-- The signature in brackets of the declaration with the name `key` in `Program.defaults`. -/
def signatureOf (p : Program) (key : Name) : Option CtSig :=
  let (owner, f) := match key.splitOn "." with
    | [s, m] => (some s, m)
    | _ => (none, key)
  let base := baseName f
  signature? p (signatureKey owner base (if f == base then 0 else (f.drop (base.length + 1)).toNat?.getD 0))

/-- The program `p` where each `lambda` that is a default value has the types that its parameter
gives it. -/
def withDefaultLambdas (p : Program) : Program :=
  let sigOf (key : Name) : CtSig :=
    let own := (signatureOf p key).getD {}
    { own with params := own.params ++ match key.splitOn "." with
        | [s, _] => ((signature? p s).getD {}).params
        | _ => [] }
  let signatures := if !p.signatures.any (·.2.params.any (·.default.isSome)) then p.signatures else
    p.signatures.map fun (key, sig) => (key, typedSig p sig)
  { p with signatures, defaults := p.defaults.map fun (key, ds) =>
      if ds.any (·.2 matches .call ..) then (key, typedDefaults p (sigOf key) (defaultParams p key).1 ds) else (key, ds) }

end MojoGrimoire.Comptime
