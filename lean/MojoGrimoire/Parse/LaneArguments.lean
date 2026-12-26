import MojoGrimoire.Parse.PlainLines
import MojoGrimoire.Core.Number

/-!
The arguments in brackets of an operation on vectors (#1813).

`v.slice[4, offset=2]()` names another type of vector and an offset, and other
methods a type of number, an order of bytes, or the lanes to pick.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- An argument in brackets of an operation on vectors: a number, which also
stands for a truth value, the name of a member of `DType`, or an order of bytes, whether
the greatest one comes first. -/
inductive LaneArg where
  | int (n : Int)
  | dtype (t : NumTy)
  | order (greatest : Bool)

/-- The argument that the tokens `ts` are. -/
def laneArg? : List Tok → Option LaneArg
  | [.int n] => some (.int n)
  | [.sym "-", .int n] => some (.int (-n))
  | [.ident "True"] => some (.int 1)
  | [.ident "False"] => some (.int 0)
  | [.sym ".", .ident "big"] => some (.order true)
  | [.sym ".", .ident "little"] => some (.order false)
  | [.ident "DType", .sym ".", .ident t] | [.sym ".", .ident t] => (NumTy.ofDType? t).map .dtype
  | _ => none

/-- The name `m` without its brackets, and the arguments in them, each after
the name of its parameter if it has one. -/
def laneArgs? (m : Name) : Option (Name × List (Option Name × LaneArg)) := do
  if !m.endsWith "]" then return (m, [])
  let base := (m.takeWhile (· != '[')).toString
  let toks ← (lex ((m.drop (base.length + 1)).dropEnd 1).toString).toOption
  let toks := (toks.map (·.tok)).filter (· != .newline)
  if toks.isEmpty then return (base, [])
  let args ← (toks.splitOn (.sym ",")).mapM fun
    | .ident x :: .sym "=" :: ts => (laneArg? ts).map (some x, ·)
    | ts => (laneArg? ts).map (none, ·)
  pure (base, args)

/-- The argument for the parameter `x`, the one at the index `i`. -/
def laneArgAt (args : List (Option Name × LaneArg)) (i : Nat) (x : Name) : Option LaneArg :=
  (args.lookup (some x)) <|> (args[i]?.bind fun (y, a) => if y.isNone then some a else none)

/-- The number for the parameter `x`, the one at the index `i`, or `n` when
none is given. -/
def laneNumber (args : List (Option Name × LaneArg)) (i : Nat) (x : Name) (n : Option Int := none) : Option Int :=
  match laneArgAt args i x with
  | some (.int k) => some k
  | some _ => none
  | none => n

/-- The number type for the parameter `x`, the one at the index `i`. -/
def laneType (args : List (Option Name × LaneArg)) (i : Nat) (x : Name) : Option NumTy :=
  match laneArgAt args i x with
  | some (.dtype t) => some t
  | _ => none

/-- Whether the arguments `args` of `as_bytes` or `from_bytes` ask for the greatest
byte first, if they fit: at most one, by its name (#2079). -/
def greatestFirst? : List (Option Name × LaneArg) → Option Int
  | [] => some 0
  | [(some "endian", .order greatest)] => some greatest.toNat
  | _ => none

end MojoGrimoire.Parse
