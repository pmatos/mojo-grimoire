import MojoGrimoire.Parse.Functions

/-!
Which declaration a call of an assert of `std.testing` runs (#1824).

The first argument chooses it, as for the functions of the prelude (`TyEnv.functionCall`).
A call may give a place with `location=`, an optional `SourceLocation`: the error then
has that place, unless it is `None`, and otherwise that of the call.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of a place. A program that does not import `SourceLocation` has it under a
name that it cannot write (`smallTokens`). -/
def locationTy (prog : Program) : Ty :=
  .struct (if prog.structs.any (·.name == hiddenLocation) then hiddenLocation else "SourceLocation")

/-- The call of the assert `f` on the inferred arguments `rs`, the first of the type `t`,
when a declaration takes them: two values that can be compared and written, or one that has
a truth, and a message. `place` is what the name of the function that it runs says of its
place, and `spot` the argument of `location=`, if any. -/
def TyEnv.assertCall (prog : Program) (env : TyEnv) (f place : Name) (t : Ty) (rs spot : List TypedArg) :
    Option (Expr × Option Ty) :=
  let g := f ++ place ++ (if spot.isEmpty then "" else spotMark)
  let one := locationTy prog
  let held := optionalOf one
  -- The program need not name the type of optional places itself, so that it may not declare it yet.
  let spot := spot.map fun r => (wrapped held one r).getD r
  let call (ts : List Ty) := callFor prog env g (ts ++ spot.map fun _ => held) (rs ++ spot) .noneType
  let taking (ts : List Ty) (fits : Bool) := do
    guard (fits && (rs.length == ts.length || rs.length == ts.length + 1))
    call ((ts ++ [Ty.string]).take rs.length)
  match f with
  | "assert_equal" | "assert_not_equal" => taking [t, t] (equatable prog t && printable prog t)
  | "assert_true" | "assert_false" => taking [t] (isBoolable prog t)
  | "assert_almost_equal" => do
    guard (t matches .num (.float _))
    call ([t, t, .string] ++ mathSig.closeness)
  | _ => none

/-- The call of the assert that `callee` names on the inferred arguments `args`. When no
declaration takes them, the error is that of an overloaded function for `assert_equal`. The
others have one declaration each, so that the error is about the first argument that does
not fit, or about the number of arguments. -/
def TyEnv.assertedCall (prog : Program) (env : TyEnv) (callee : Name) (args : Thunk (List TypedArg)) :
    Option (Expr × Option Ty) := do
  let (given, f) := givenNames callee
  guard (assertFunctions.contains f && libraryNames prog f)
  let (places, given) := given.partition (·.startsWith placeMark)
  let all := args.get
  let (rs, spot) := all.splitAt (all.length - if given.contains "location" then 1 else 0)
  let rs := (settled f (given.filter (· != "location")) rs).getD rs
  let fitting := do
    let r ← rs.head?
    env.assertCall prog f (places.headD "") (← materialized r.1 r.2) rs spot
  if let some r := fitting then return r
  let passed (rs : List TypedArg) := rs.map (borrowedTransfer ·.1)
  match mathSig f with
  | none => return (.call (noMatchName f) (passed all), none)
  | some sig =>
    -- A message or a place that does not fit is an error of the type of an argument too.
    let n := sig.params.length
    return (.call (misfitMark ++ f) (passed (if rs.length == n + 1 then rs.take n else rs)), none)

end MojoGrimoire.Parse
