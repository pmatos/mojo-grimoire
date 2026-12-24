import MojoGrimoireGen.Full.State

/-!
The tuples of the generator over the whole subset (#1793): the types that a
program draws, and their literals.

A program draws one or two tuple types, of one to three elements each: one
of scalars, which its structs may hold in a field, and one that may hold
its structs too. In the generator's context a tuple is what a struct is, a
value with parts: each element `t[k]` is a place, read, assigned, passed
`mut` and bound by `ref` as a field is. The whole is copied as the least
free of its elements.

Every element of a literal has its element's type before anything is
expected of it, so that the literal has the same type as an argument, where
nothing converts it, as in a declaration. A literal nested in an expression
holds at least one element that is no place: the model builds a literal of
places in its turn, and the compiler with the operands around it (`z_*` in
`tests/sweep/tuples/`).
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoireGen

/-- A tuple type of one to three elements whose types are among `ts`. -/
def genTupleTy (ts : List Ty) : G Ty := do
  let n ← weighted [(1, pure 1), (4, pure 2), (2, pure 3)] (pure 2)
  pure (tupleTy (← (List.range n).mapM fun _ => pick ts .int))

/-- The tuple literal of the elements `es`. -/
def tupleLit (es : List Expr) : Expr := .call tupleCall es

end MojoGrimoireGen.Full
