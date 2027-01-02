import MojoGrimoire.Comptime.Apply
import MojoGrimoire.Comptime.VectorTypes

/-!
The values in brackets that calls of some functions of the library compute (#1906).

`rotate_bits_left[k](x)` turns by a number of places that is known at compile time, and
`prefetch[o](p)` takes its options there. The value stands in the program that runs. The
other functions of `std.bit` take only the type of their argument, by keyword. The rules are in
`tests/sweep/bits/README.md` and `tests/sweep/system/README.md`.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The parameters in brackets of the function `g` of `std.bit` or of `prefetch`. -/
def libraryBrackets (g : Name) : CtSig :=
  if turnFunctions.contains g then { params := [{ name := "shift", bounds := ["Int"] }] }
  else if adviceFunctions.contains g then { params := [{ name := "params", bounds := ["PrefetchOptions"] }] }
  else { params := [{ kind := .inferred, name := "dtype", bounds := ["DType"] },
    { kind := .inferred, name := "width", bounds := ["SIMDLength"] }] }

/-- The whole number that the value `v` is, if it is known. -/
def countOf? : Meaning → Option Int
  | .value (.int k) _ => some k
  | .value (.num (.int x)) _ => some x.toInt
  | _ => none

/-- Whether the value `v` of the options of `prefetch` says that the program will write. -/
def advisesWriting : Meaning → Bool
  -- The fields come last, and that one is the first of three, a struct with a number.
  | .value (.call "PrefetchOptions" es) _ => (es.drop (es.length - 3)).head?.any fun
    | .call _ es => (es.getLast?.bind fun v => countOf? (.value v .unknown)) == some 1
    | _ => false
  | _ => false

/-- The call of the function `g` of `std.bit` or of `prefetch` with `brackets` in brackets and the arguments
`args`, if the program imports it and nothing hides it. The count of a turn and whether a `prefetch` is
for writing stay in brackets as literals. The type that a keyword gives the argument of another function
has to be the one that it has on its own. -/
def bracketCall? (r : Reader) (sc : Scope) (g : Name) (brackets : List BracketArg) (args : List Expr) :
    M (Option Expr) := do
  if !(bitFunctions.contains g || adviceFunctions.contains g) || !(← get).source.imported.contains g then return none
  if (sc.names.lookup g).isSome || !(← candidates g).isEmpty then return none
  let sig := libraryBrackets g
  -- What the brackets hold comes before how many values they take.
  for (_, e) in brackets do discard (r.expr { sc with static := true } e)
  let given ← givenValues r sc g sig [] brackets ([], [])
  if brackets.isEmpty then reject sc (.arityMismatch g 1 0)
  let args ← args.mapM (r.expr sc)
  match given.lookup "shift", given.lookup "params" with
  | some v, _ => return some (.call s!"{g}[shift={(countOf? v).getD 0}]" args)
  | _, some v => return some (.call (if advisesWriting v then s!"{g}[params=True]" else g) args)
  | none, none =>
    if let (some (.value d _), [a]) := (given.lookup "dtype", args) then
      let t ← typeOf sc a
      let lane := (t.bind Ty.vector?).map (·.lane)
      if a matches .int _ || lane.any fun u => some (dtypeValue u.dtypeName) != some d then
        reject sc (.typeMismatch .unknown .unknown)
    return some (.call g args)

end MojoGrimoire.Comptime
