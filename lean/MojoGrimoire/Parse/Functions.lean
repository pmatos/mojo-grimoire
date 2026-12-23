import MojoGrimoire.Parse.FunctionSource
import MojoGrimoire.Parse.Hashing
import MojoGrimoire.Parse.Binary

/-!
Which declaration a call of a function of the prelude runs (#1824).

The types of the arguments choose it, the first one first: a later argument
of the same parameter type is converted to it, as a literal is, or a value
that an `@implicit` initializer takes. A call that no declaration takes
fails as a call of an overloaded function does, or, for a function with one
declaration, by the argument that does not fit.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- An inferred argument with the type that a variable holding it has. -/
abbrev TypedArg := Expr × Option Ty

/-- The argument `r` where a value of the type `t` is read, when it is one or
becomes one. A literal of a float beside an integer stays under the
conversion, which is an error of its own. -/
def argumentFor (prog : Program) (env : TyEnv) (t : Ty) (r : TypedArg) : Option Expr :=
  let read := fun e => some (borrowedTransfer e)
  if materialized r.1 r.2 == some t then read (given t r).1
  else if let .num _ := t then
    if (literalNumber? r.1).isSome then read (given t r).1 else none
  else if let some r := converted? prog t r then read r.1
  else match untypedList r.1 with
    | some _ => (env.literalFit prog t r.1).bind fun fits => if fits then read (env.retype prog t r.1).1 else none
    | none => none

/-- The call of the function `g` of the prelude on the arguments `rs`, whose
parameters have the types `ts`, with its result `u`, when they fit. -/
def callFor (prog : Program) (env : TyEnv) (g : Name) (ts : List Ty) (rs : List TypedArg) (u : Ty) :
    Option (Expr × Option Ty) := do
  guard (ts.length == rs.length)
  let es ← (ts.zip rs).mapM fun (t, r) => argumentFor prog env t r
  pure (.call (functionName g (ts.map Print.tyText)) es, some u)

/-- Whether `min` and `max` take values of the type `t`: they are compared
and copied. -/
def comparedAndCopied (prog : Program) : Ty → Bool
  | .array t _ => comparedAndCopied prog t
  | t => conformsTo prog t "Comparable" && copyingOf prog t != .none

/-- Whether a loop can walk a value of the type `t` by reference, and test
each element for truth. -/
def walksTruths (prog : Program) (t : Ty) : Bool :=
  (rangeType? t).isSome || match t with
  | .list u | .array u _ => boolable u
  | _ => false
where
  /-- Whether a value of the type `t` can be tested for truth. -/
  boolable : Ty → Bool
    | .num _ | .bool | .string | .list _ => true
    | t => conformsTo prog t "Boolable"

/-- The call of the function `f` of the prelude on the inferred arguments
`rs`, the first of the type `t`, when a declaration takes them. -/
def TyEnv.fittingCall (prog : Program) (env : TyEnv) (f : Name) (t : Ty) (rs : List TypedArg) :
    Option (Expr × Option Ty) :=
  let number := t matches .num (.int _) | .num (.float _)
  match f, rs.length with
  | "min", n | "max", n =>
    if comparedAndCopied prog t then callFor prog env f (List.replicate n t) rs t else none
  | "abs", 1 =>
    if number then callFor prog env f [t] rs t else do
      guard (conformsTo prog t "Absable")
      let (_, fd) ← declaredMethod prog (some t) "__abs__"
      callFor prog env f [t] rs fd.result
  | "round", n => if number && n ≤ 2 then callFor prog env f ([t, .int].take n) rs t else none
  | "divmod", 2 => do
    guard number
    callFor prog env f [t, t] rs (.struct (tupleName [Print.tyText t, Print.tyText t]))
  | "pow", 3 => if t matches .num (.int _) then callFor prog env f [t, t, t] rs t else none
  | "swap", 2 => some (.call (functionName f [Print.tyText t]) (rs.map (borrowedTransfer ·.1)), some .noneType)
  | "any", 1 | "all", 1 =>
    if number || walksTruths prog t then callFor prog env f [t] rs .bool else none
  | _, 1 => do
    let (_, before) ← digitBase? f
    let (t, rs) ← match t, rs with
      | .bool, (e, _) :: rs => some (Ty.int, (.unary (.cast (.int .int)) e, some Ty.int) :: rs)
      | .num (.int _), rs => some (t, rs)
      | _, _ => none
    callFor prog env f [t, .string] (rs ++ [(.str before, some (.str before))]) .string
  | _, _ => none

/-- The call of the prelude's function `f`, one of `libraryFunctions`, on the
inferred arguments `args`: that of the declaration that takes them. One that
none takes is a call of a function that no overload fits, or of the one
declaration (`MojoGrimoire.Check.unfitSig`). An argument without a type has an
error of its own. -/
def TyEnv.functionCall (prog : Program) (env : TyEnv) (f : Name) (args : Thunk (List TypedArg)) :
    Option (Expr × Option Ty) := do
  guard (libraryFunctions.contains f && builtinName prog f)
  let rs := args.get
  if let some r := vectorFunction f rs then return r
  if f == "pow" then if let [a, b] := rs then
    if rs.all fun r => (materialized r.1 r.2).any (· matches .num _) then return env.binary prog .pow a.1 b.1 a b
  let fitting := do
    let r ← rs.head?
    env.fittingCall prog f (← materialized r.1 r.2) rs
  if let some r := fitting then return r
  guard (unfitSig f).isNone
  pure (.call (noMatchName f) (rs.map (borrowedTransfer ·.1)), none)

/-- The call of `min` or `max` with the type of its parameters written,
`max[T](…)`, whose callee is `c`: `infer` gives the arguments for the
parameters. -/
def explicitFunction (prog : Program) (c : Expr) (infer : List Param → List Expr) : Option (Expr × Option Ty) := do
  let .place (.index (.var f) a) := c | none
  guard ((f == "min" || f == "max") && builtinName prog f)
  let n := (infer []).length
  match typeArgTy prog (typeArgText a) with
  | .ok t =>
    guard (comparedAndCopied prog t)
    pure (.call (functionName f (List.replicate n (Print.tyText t))) (infer (List.replicate n ⟨.read, "x", t⟩)), some t)
  | .error _ => pure (.call (noMatchName f) (infer []), none)

end MojoGrimoire.Parse
