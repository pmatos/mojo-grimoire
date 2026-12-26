import MojoGrimoire.Comptime.VectorTypes
import MojoGrimoire.Comptime.TypeArguments

/-!
The types of the library that count something in their brackets, where a program
writes them (#2060, #2061): `Array[T, n]`, `StaticTuple[T, n]`, `IndexList[n]` and
`BitSet[n]`. A number below zero makes a type too, which `lengthOf` marks: only a
value of such an array is an error.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type `h[args]` when `h` is one of those types. The numbers of a list of
indices are of the type `DType.int64` where it names none. -/
def sizedType? (r : Reader) (sc : Scope) (h : Name) (args : List BracketArg) : M (Option Ty) := do
  let element (e : Expr) : M Ty := do
    let .type t ← r.meaning sc .unknown e | notType sc e
    pure t
  let number (e : Expr) : M Nat := do
    let .value e _ ← r.meaning { sc with static := true } .int e | reject sc (.typeMismatch .int .unknown)
    match (plainNorm e).int? with
    | some k => pure (lengthOf k)
    | none =>
      if h == "Array" then if ← isCheck e then addExtra (.expr e)
      sizeOf e
  match h, args with
  | "Array", [(_, t), (_, n)] => pure (some (.array (← element t) (← number n)))
  | "StaticTuple", [(_, t), (_, n)] => pure (some (appliedTy h [← element t, literalTy (← number n)]))
  -- The type of the numbers is given by its name alone.
  | "IndexList", (_, _) :: (none, .place (.field (.var "DType") _)) :: _ => reject sc (.arityMismatch h 1 args.length)
  | "IndexList", [(_, n), (_, d)] =>
    let k ← number n
    let v ← laneTypeIn r sc d
    pure (some (appliedTy h (literalTy k :: if v == .int .int64 then [] else [.num v])))
  | "IndexList", [(_, n)] | "BitSet", [(_, n)] => pure (some (appliedTy h [literalTy (← number n)]))
  | _, _ => pure none

end MojoGrimoire.Comptime
