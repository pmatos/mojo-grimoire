import MojoGrimoire.Check.Operators

/-!
The operand counts checked on operator declarations, including those
whose syntax is outside the subset (#215). The pin 1.3.0.dev2026111905
rejects four operands on every name below and accepts that count on
the non-operators. The power methods differ at three.
-/

namespace MojoGrimoireTest.Check.OperatorArity

open MojoGrimoire.Core MojoGrimoire.Check

private def misfit (m : Name) (n : Nat) (outParam := false) (result := Ty.noneType) :
    Option CheckError :=
  let inputs := (List.range n).map fun i =>
    if i == 0 then Param.mk .read "self" (.struct "T") else Param.mk .read s!"a{i}" .int
  let params := if outParam then inputs ++ [⟨.out, "r", .int⟩] else inputs
  operatorMisfit { name := m, params, result, body := [] }

private def fixed (m : Name) (n : Nat) : Bool :=
  misfit m (n - 1) == some (.arityMismatch m n (n - 1)) &&
  misfit m n == none &&
  misfit m (n + 1) == some (.arityMismatch m n (n + 1))

#guard ["__neg__", "__pos__", "__invert__", "__bool__", "__await__"].all
  fun m => fixed m 1

-- The only count that fits reaches the required MLIR result (#1172).
#guard misfit "__mlir_i1__" 0 == some (.arityMismatch "__mlir_i1__" 1 0)
#guard misfit "__mlir_i1__" 1 == some (.invalidReturn "__mlir_i1__")
#guard misfit "__mlir_i1__" 1 true == some (.invalidReturn "__mlir_i1__")
#guard misfit "__mlir_i1__" 2 == some (.arityMismatch "__mlir_i1__" 1 2)

#guard ["__eq__", "__ne__", "__lt__", "__le__", "__gt__", "__ge__", "__contains__",
  "__is__", "__isnot__", "__rpow__"].all fun m => fixed m 2

#guard ["add", "sub", "mul", "matmul", "truediv", "floordiv", "mod", "lshift", "rshift",
  "and", "or", "xor"].all fun op => ["", "r", "i"].all fun p => fixed s!"__{p}{op}__" 2

#guard ["__pow__", "__ipow__"].all fun m =>
  misfit m 1 == some (.arityMismatch m 2 1) &&
  misfit m 2 == none && misfit m 3 == none &&
  misfit m 4 == some (.arityMismatch m 3 4)

-- An out parameter gives the result. A bad count precedes a bad result.
#guard misfit "__add__" 1 true == some (.arityMismatch "__add__" 2 1)
#guard misfit "__neg__" 1 true == none
#guard misfit "__pow__" 3 true == none
#guard misfit "__ipow__" 4 false .int == some (.arityMismatch "__ipow__" 3 4)
#guard misfit "__ipow__" 3 false .int == some (.invalidReturn "__ipow__")
#guard misfit "__iand__" 2 true == some (.invalidReturn "__iand__")

#guard ["__call__", "__getitem__", "__setitem__", "__len__", "__in__", "__rcontains__",
  "__not__", "__is_not__", "__rlt__"].all fun m => misfit m 1 == none && misfit m 4 == none

end MojoGrimoireTest.Check.OperatorArity
