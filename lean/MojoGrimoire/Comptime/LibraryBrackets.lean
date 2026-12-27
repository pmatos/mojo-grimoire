import MojoGrimoire.Comptime.Bind
import MojoGrimoire.Comptime.Conditions
import MojoGrimoire.Comptime.TypeArguments
import MojoGrimoire.Comptime.Lambdas
import MojoGrimoire.Comptime.OpenCalls
import MojoGrimoire.Comptime.VectorTypes
import MojoGrimoire.Core.ArrayParts
import MojoGrimoire.Core.Variant
import MojoGrimoire.Parse.Hashing

/-!
The calls of methods of the library with arguments in brackets (#2059, #2060):
each constant and each type in these is written out, `t.get[2]()` for
`t.get[K]()`.

`a^.repeat[k]()` is an array of the type `Array[T, n * k]`, so `k` is a constant,
and it is above zero. This pass finds that length and writes it in place of `k`
(`MojoGrimoire.Core.repeatName`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The number of the array type that `n` elements repeated `k` times have. -/
def repeatedLength (n : Nat) (k : Expr) : M Nat := do
  match (plainNorm k).int? with
  | some j => if n < unknownLength then return n * j.toNat
  | none => pure ()
  sizeOf (.binary .mul ((← get).sizeValue n) k)

/-- The call `q.repeat[k]()` of the array `q`, whose arguments in brackets are
`brackets`, or `none` when `q` is no array. Whether `k` is above zero is a
condition like one after `where`. -/
def repeatCall? (r : Reader) (sc : Scope) (q : Place) (brackets : List BracketArg) (args : List Expr) :
    M (Option Expr) := do
  let some (.array _ n) ← typeOf sc (.place q) | pure none
  unless args.isEmpty do return some (← erroneous sc (.arityMismatch "repeat" 0 args.length))
  let e ← match assignArgs "repeat" [{ name := "n", bounds := [] }] brackets with
    | .ok [(_, [e])] => pure e
    | .ok _ => return some (← erroneous sc (.arityMismatch "repeat" 1 0))
    | .error why => return some (← erroneous sc why)
  let .value k t ← r.meaning { sc with static := true } .unknown e
    | return some (← erroneous sc (.typeMismatch .int .unknown))
  if t matches .num (.float _) then return some (← erroneous sc (.unprovenConstraint "repeat"))
  unless t == .int || t == lengthTy || t == .unknown do return some (← erroneous sc (.typeMismatch .int t))
  match (← told r sc (.binary .gt e (.int 0))).1 with
  | some true => pure (some (.method q (repeatName (← repeatedLength n k)) []))
  | some false => some <$> erroneous sc (.violatedConstraint (.struct "repeat") "where")
  | none => some <$> erroneous sc (.unprovenConstraint "repeat")

/-- The call `q.__hash__[H](args)` of a value of the library's types, whose hasher is of the type `H`: one without
the brackets, as the hasher has its type already, when `H` is a type of hashers (#2056). -/
def hashBrackets? (r : Reader) (sc : Scope) (q : Place) (m : Name) (brackets : List BracketArg) (args : List Expr) :
    M (Option Expr) := do
  let ("__hash__", [(_, e)]) := (m, brackets) | pure none
  let q ← r.place sc q
  let own ← match ← typeOf sc (.place q) with
    | some (.struct s) => do pure (((← get).structs.lookup s).isSome)
    | t => pure t.isNone
  if own then return none
  let some (.type t) ← typeOrTraits? r sc e | pure none
  if isHasher (← get).source (some t) then some <$> (.method q m <$> args.mapM (r.expr sc))
  else some <$> erroneous sc (.typeMismatch (.struct "Hasher") t)

/-- The callee `f` that makes a table from keywords (`keywordMaker?`), with the type that its
text names read: the program may declare the arguments of this type. -/
def tableMaker? (r : Reader) (sc : Scope) (f : Name) : M (Option Name) := do
  let some (t, _) := (keywordMaker? f).filter (isAppliedName ·.1) | pure none
  pure (some (Print.tyText (← r.ty sc (writtenTy (.struct t))) ++ (f.drop t.length).toString))

/-- The name `m[T, …]` of the method `m` of a variant with the types that its `brackets` name. -/
def typedCallee (r : Reader) (sc : Scope) (m : Name) (brackets : List BracketArg) : M Name := do
  let ts ← brackets.mapM fun (_, e) => return match ← typeOrTraits? r sc e with
    | some (.type t) => Print.tyText t
    | _ => ""
  pure (m ++ "[" ++ ", ".intercalate ts ++ "]")

/-- The call `q.m[brackets](args)` when `m` is a method of the library that takes
types or a number in brackets: one of a variant, `get` of a static tuple, or
`repeat` of an array. -/
def libraryBrackets? (r : Reader) (sc : Scope) (q : Place) (m : Name) (brackets : List BracketArg)
    (args : List Expr) : M (Option Expr) := do
  if m == "repeat" then return ← repeatCall? r sc q brackets args
  if isVariantMethod m && !brackets.isEmpty then
    return some (.method q (← typedCallee r sc m brackets) args)
  if m == "get" then if let [(_, e)] := brackets then
    if let .value e _ ← r.meaning { sc with static := true } .int e then
      return some (.method q (m ++ "[" ++ Print.exprText 0 e ++ "]") args)
  pure none

/-- The value that `t.__init__(args)` or `t.__init__[brackets]()` makes when `t` is a type of
static tuples: one with these elements. Another number of them is an error of its instantiation. -/
def staticInit? (r : Reader) (sc : Scope) (t : Ty) (m : Name) (brackets : List BracketArg)
    (args : List Expr) : M (Option Expr) := do
  let .fn ps g _ := t | pure none
  let ([_, n], true) := (ps.types, m == "__init__" && appliedGeneric? g == some "StaticTuple") | pure none
  if brackets.isEmpty then return some (.list t (← args.mapM (r.expr sc)))
  let es ← brackets.mapM fun (_, e) => r.expr { sc with static := true } e
  pure (some (if typeNumber? n == some es.length then .list t es else otherType t))

/-- The arguments `args` of `q^.deinit_with(…)`, where a `lambda` that names no type
takes an element of the collection `q`. -/
def endingLambda (r : Reader) (sc : Scope) (p : Place) (args : List Expr) : M (List Expr) := do
  let [e] := args | pure args
  unless e.lambda?.any fun (h, _) => h.params.any (·.ty == .unknown) do return args
  let element : Option Ty ← match ← typeOf sc (.place (← r.place sc p)) with
    | some (.list t) | some (.array t _) => pure (some t)
    | some (.struct s) => pure (((appliedArguments (← get).out s).getD []).head?)
    | _ => pure none
  pure (element.elim args fun t => [withTypes (.fn (FnParams.ofList [(none, .read, t)]) .noneType .plain) e])

/-- Whether `q^.deinit_with(g)` ends a value of the library by a compile-time parameter `g` of a function type:
only the name of a function, or a closure, fits the parameter of the method. -/
def endsByConstant (r : Reader) (sc : Scope) (p : Place) (args : List Expr) : M Bool := do
  let [.place (.var g)] := args | pure false
  let some (.value _ (.fn ..)) ← r.known sc (.var g) | pure false
  match ← typeOf sc (.place (← r.place sc p)) with
    | some (.struct s) => pure (← sourceStruct? s).isNone
    | t => pure t.isSome

/-- The call `Array[T, n](fill_with=f)` or `Array[T, n](fill_with_unrolled=f)` when
`arg` is this argument, where `callee` is the array type `t`. A `lambda` takes
an `Int` where it names no type, and a function with a parameter in brackets is called with
each index in turn. -/
def arrayFrom? (r : Reader) (sc : Scope) (callee : Name) (t : Ty) (arg : Expr) : M (Option Expr) := do
  let .array u n := t | pure none
  match splitKeyword arg with
  | (some "fill_with", e) =>
    let some (h, body) := e.lambda? | do
      -- A function with a parameter in brackets is no function of an `Int`.
      let .place (.var g) := e | pure none
      pure ((← openCallee r sc (.var g)).map fun _ => .call (noMatchName callee) [])
    let e := lambdaExpr { h with result := if h.result == .unknown then u else h.result } body
    let e ← r.expr sc (withTypes (.fn (FnParams.ofList [(none, .read, .int)]) u .plain) e)
    pure (some (.call callee [keywordArg "fill_with" e]))
  | (some "fill_with_unrolled", .place (.var g)) =>
    if n ≥ unknownLength then return none
    let each (i : Nat) : Expr := .call s!"{g}[{i}]" []
    pure (some (.list t (← (List.range n).mapM fun i => r.expr sc (each i))))
  | _ => pure none

/-- The value that the call of `callee`, `g[brackets](args)`, makes when `g` is
`Array` with one of those arguments, or `Index` with the type of its numbers. -/
def libraryCall? (r : Reader) (sc : Scope) (callee g : Name) (brackets : List BracketArg) (args : List Expr) :
    M (Option Expr) := do
  if (← sourceStruct? g).isSome then return none
  match g, brackets, args with
  | "Array", _, [e] => do
    if (splitKeyword e).1.isNone then return none
    match ← r.known sc (.var callee) with
    | some (.type t) => arrayFrom? r sc (Print.tyText t) t e
    | _ => pure none
  | "Index", [(some "dtype", d)], es => do
    let k ← laneTypeIn r sc d
    let es ← es.mapM (r.expr sc)
    pure (some (indexList (literalTy es.length :: if k == .int .int64 then [] else [.num k]) es))
  | _, _, _ => pure none

end MojoGrimoire.Comptime
