import MojoGrimoire.Comptime.ExpectedMembers
import MojoGrimoire.Comptime.Names
import MojoGrimoire.Comptime.OpenGetters
import MojoGrimoire.Comptime.VectorTypes

/-!
The order of the bytes in the brackets of `as_bytes` and `from_bytes`
(`byteOrderCallee`), and the constants in those of a method (`constantCallee?`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The name `m`, `as_bytes` or `from_bytes`, with the order of the bytes that its
brackets give written out, `m[endian=.big]` (#2079). Brackets that hold anything
else, as `m[0]` does, do not fit. -/
def byteOrderCallee (r : Reader) (sc : Scope) (m : Name) (brackets : List BracketArg) : M Name := do
  match brackets with
  | [] => return m
  | [(some "endian", .call f [.str x])] => if f == expectedMember then return s!"{m}[endian=.{x}]"
  | [(some "endian", e)] =>
    let sc := { sc with static := true }
    if let .value _ t ← r.meaning sc .unknown e then
      unless t == .struct "Endian" || t == .unknown do reject sc (.typeMismatch (.struct "Endian") t)
    let big := Expr.binary .eq e (.place (.field (.var "Endian") "big"))
    match ← r.meaning sc .bool big with
    | .value (.bool greatest) _ => return s!"{m}[endian=.{if greatest then "big" else "little"}]"
    -- A parameter in the body of its own declaration.
    | .value .. => return if (← get).checking then m else s!"{m}[0]"
    | _ => pure ()
  | _ => pure ()
  pure s!"{m}[0]"

/-- The name of the method `m`, which is `n` with `brackets`, with the constants in
its brackets written out, when it is a method of vectors, one that reads or writes
them in memory, `as_bytes` or `from_bytes`, and no struct of the program has a
method of that name. -/
def constantCallee? (r : Reader) (sc : Scope) (m n : Name) (brackets : List BracketArg) : M (Option Name) := do
  let bytes := byteMethods.contains n
  if !(bytes || (vectorParameters ++ laneMoves).contains n) || (← isOpenMethod n) then return none
  some <$> if bytes then byteOrderCallee r sc n brackets else vectorCallee r sc m

end MojoGrimoire.Comptime
