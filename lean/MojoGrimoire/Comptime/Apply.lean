import MojoGrimoire.Comptime.Arguments

/-!
What a declaration with parameters is with arguments in brackets: what it
stands for when every parameter has a value, and otherwise the same
declaration with fewer parameters open, `P[3, _]`
(`tests/sweep/open-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Tries each of the readings `xs` in order, and gives the first that is not
rejected, or the error of the last. -/
def firstOf {α β : Type} (other : M β) (f : α → M β) : List α → M β
  | [] => other
  | [a] => f a
  | a :: as => do
    let st ← get
    match (f a).run st with
    | .ok (b, st) => set st; pure b
    | .error (.rejected _) => firstOf other f as
    | .error e => throw e

/-- How many parameters the types of the arguments of the function `c` leave
open. -/
def openCount (c : Nat × FunDecl × CtSig) : Nat :=
  c.2.2.params.countP (isOpened ·.name) + c.2.1.params.countP (opensDefault c.2.2.params ·.ty)

/-- The functions of the program named `g`, each with its index and its
signature in brackets. -/
def candidates (g : Name) : M (List (Nat × FunDecl × CtSig)) := do
  let p := (← get).source
  let all := p.funs.zipIdx.filter fun (fd, _) => fd.name == g
  let all := all.zipIdx.map fun ((fd, i), k) => (i, fd, (signature? p (signatureKey none g k)).getD {})
  -- The fewer parameters the types of the arguments leave open, the better.
  pure (all.mergeSort fun a b => openCount a ≤ openCount b)

/-- The value that a use of the function `g` of the program is. -/
def functionValue (r : Reader) (g : Name) : M Meaning := do
  requestPlain r g
  pure (.value (.place (.var g)) .unknown)

/-- What the declaration `g` with the parameters `sig` is after the arguments
`args` in brackets, where `start` says what it had before: `whole` of the
values of all parameters, or an open type. One that the brackets do not mention
has its default value; one before `//` stays to be inferred. -/
def boundTo (r : Reader) (sc : Scope) (g : Name) (sig : CtSig) (start : Start) (args : List BracketArg)
    (whole : List (Name × Meaning) → M Meaning) : M Meaning := do
  let left := openFrom sig start
  if left.isEmpty then reject sc (.arityMismatch g 0 args.length)
  let bound ← givenValues r sc g sig (namesAround sig start) args start
  let open_ := (leftOpen left args).filter fun x => (bound.lookup x).isNone
  let rest := left.filter fun p => (bound.lookup p.name).isNone && !open_.contains p.name && p.kind != .variadic
  if open_.isEmpty && rest.all (·.default.isSome) then return ← whole (← bindParams r sc g sig [] args (start := start))
  if rest.any (·.default.isNone) then reject sc (.arityMismatch g left.length args.length)
  return .family g (bound ++ namesAround sig start) (rest.map (·.name) ++ start.2)

/-- What the constant `c` is with the values `params` of its parameters, where
`start` has the names around it. -/
def constantWith (r : Reader) (sc : Scope) (c : CtConst) (start : Start) (params : List (Name × Meaning)) :
    M Meaning := do
  let some e := c.value | outside "a constant with no value"
  let names := params ++ namesAround c.sig start
  let g := constantKey c
  forceOf r sc g (.later (← instanceKey g names) c.ty e names (declScope g) id)

/-- The generic type `g` of the library whose parameters have the values
`params`. -/
def libraryWith (g : Name) (params : List (Name × Meaning)) : M Ty := do
  let count (e : Expr) (what : String) : M Nat := do
    match (plainNorm e).int? with
    | some k => pure k.toNat
    | none => sizeOf e what
  let values : List Meaning := params.map (·.2)
  match g, values with
  | "Array", [.type t, .value n _] => pure (.array t (← count n "the size of an array"))
  | "Scalar", [.value d _] => pure (.num (← laneOf d))
  | "SIMD", [.value d _, .value n _] => pure (VectorTy.ty ⟨← laneOf d, ← count n "a number of lanes"⟩)
  | _, ms => do
    let ts ← ms.mapM fun
      | .type t => pure [t]
      | .value n _ => return [literalTy (← count n "the size of a type")]
      | _ => pure []
    pure (libraryTy g ts.flatten)

/-- What the declaration `m` is with the arguments `args` in brackets. -/
def applied (r : Reader) (sc : Scope) (m : Meaning) (args : List BracketArg) : M Meaning := do
  let .family g given closed := m | reject sc (.arityMismatch "" 0 args.length)
  let start : Start := (given, closed)
  let p := (← get).source
  if p.structs.any (·.name == g) then
    return ← boundTo r sc g (parametersOf p g) start args fun params => do
      pure (.type (.struct (← requestStruct r g params)))
  if let some ps := libraryParams? p g then
    return ← boundTo r sc g { params := ps } start args fun params => .type <$> libraryWith g params
  match constantAt? p g with
  | some c => boundTo r sc g c.sig start args (constantWith r sc c start)
  | none =>
    let one (c : Nat × FunDecl × CtSig) : M Meaning := boundTo r sc g c.2.2 start args fun params => do
      pure (.value (.place (.var (← requestFun r c.1 params))) .unknown)
    firstOf (reject sc (.unknownVariable g)) one (← candidates g)

end MojoGrimoire.Comptime
