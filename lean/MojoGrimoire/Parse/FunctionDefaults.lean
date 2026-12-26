import MojoGrimoire.Parse.FunctionSource
import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Core.Keywords

/-!
The arguments of a call of a library function that its parameters left out
stand for (#1824).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The arguments of a call of the library's function `f` with a value for
each parameter that only a keyword reaches. The last of the inferred
arguments `rs` fill the parameters `xs` (`givenCallee`); the others have their
default values. It gives none for a prefix that is not a string literal, which
no declaration takes. -/
def settled (f : Name) (xs : List Name) (rs : List (Expr × Option Ty)) : Option (List (Expr × Option Ty)) :=
  let front := rs.take (rs.length - xs.length)
  let named := xs.zip (rs.drop front.length)
  let value (x : Name) (d : Expr × Option Ty) := (named.lookup x).getD d
  let tolerance (q : Rat) := (Expr.num (.literal (.finite q)), some (Ty.num (.float .float64)))
  let closeness := [value "rtol" (tolerance (1 / 100000)), value "atol" (tolerance (1 / 100000000)),
    value "equal_nan" (.bool false, some .bool)]
  match f with
  | "hex" | "bin" | "oct" => match named with
    | [(_, p)] => if p.1 matches .str _ || p.2 == some staticText then some (front ++ [p]) else none
    | _ => if front.length != 1 then none else
      (digitBase? f).map fun (_, before) => front ++ [(.str before, some (.str before))]
  | "any" | "all" => match named with
    | [(x, r)] => if (x == "value") == (r.2 matches some (.num _)) then some [r] else none
    | _ => some front
  | "isclose" => some (if front.length == 2 then front ++ closeness else front)
  | "assert_almost_equal" => some (match front with
    | [_, _] => front ++ (.str "", some (.str "")) :: closeness
    | [_, _, _] => front ++ closeness
    | _ => front)
  | "perm" => some (if front.length == 1 then front ++ [(.int (-1), some .int)] else front)
  | "getenv" => some (if front.length == 1 then front ++ [(.str "", some (.str ""))] else front)
  | "setenv" => some (if front.length == 2 then front ++ [(.bool true, some .bool)] else front)
  | "rotate_bits_left" | "rotate_bits_right" => some (if named.isEmpty then front.take 1 else rs)
  | "count" => some (match front with
    | [] => [value "start" (.int 0, some .int), value "step" (.int 1, some .int)]
    | [start] => [start, value "step" (.int 1, some .int)]
    | _ => front)
  -- Without its name, the number of copies is one argument too many.
  | "repeat" => some (if named.isEmpty then front ++ [(.bool false, some .bool), (.bool false, some .bool)] else rs)
  -- Whether it is for writing is no argument in parentheses.
  | "prefetch" => some (if named.isEmpty && rs.length == 2 then rs ++ rs else rs)
  | "exit" => some (if rs.isEmpty then [(.int 0, some .int)] else rs)
  | "sort" => some (front ++ [value "stable" (.bool false, some .bool)])
  | _ => some front

end MojoGrimoire.Parse
