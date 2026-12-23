import MojoGrimoireProofs.Soundness.Frame
import MojoGrimoireProofs.Soundness.ScalarProgram
import MojoGrimoireProofs.Soundness.StructFragment
import MojoGrimoireProofs.Soundness.ScalarOperators
import MojoGrimoireProofs.Soundness.ScalarRead

/-!
The scalar expression typing rules describe the operand and result types
used in the soundness proof. The variable rule uses the executable
checker’s lookup and initialization predicate, and reads a variable that
is no reference; a reference to an `Int` or a `Bool` into a whole
variable reads through it, and needs that variable initialized. The
operator rules use
its unary and binary type functions. An element `xs[i]` of a list variable
has the type of the list's elements, and its index the type `Int`. A call has the result type of the
function it runs, which may be `None`, and each of its arguments the
type of its parameter; a call of `len` that runs the standard library's
`len`, in a program that declares no function of that name, takes an
`Int` or a list variable and has the type `Int`; the operators take only scalars. Where the checker validates
ownership, a variable must be initialized; in unreachable code or in the
type phase it need not be, and the same rules give only the types.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A unary operator gives a scalar. -/
theorem unaryTy_result {op : UnOp} {ta t : Ty} (checked : unaryTy op ta = .ok t) :
    t = .int ∨ t = .bool := by
  cases op <;> cases ta <;> simp [unaryTy] at checked
  all_goals first
    | (injection checked with h; subst h; exact Or.inl rfl)
    | (injection checked with h; subst h; exact Or.inr rfl)
    | cases checked

/-- A binary operator on scalars gives a scalar. -/
theorem binaryTy_result {op : BinOp} {ta tb t : Ty} (a : ta = .int ∨ ta = .bool)
    (b : tb = .int ∨ tb = .bool) (checked : binaryTy op ta tb = .ok t) : t = .int ∨ t = .bool := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> cases op <;> cases checked <;> simp

/-- Every derivation of an expression that is no construction gives a
value type. -/
theorem ScalarTypedAs.valueTy {prog strict vars e t} (h : ScalarTypedAs prog strict vars e t)
    (notCons : NotConstruct prog e) : ValueTy t := by
  induction h with
  | int => exact .inl rfl
  | bool => exact .inr (.inl rfl)
  | var _ _ t _ | refVar _ _ t _ | elem _ _ _ t _ _ => rcases t with h | h <;> simp [ValueTy, h]
  | call _ _ result => exact result
  | len | lenList => exact .inl rfl
  | print _ _ _ _ => exact .inr (.inr rfl)
  | unary arg _ checked ih =>
    rcases unaryTy_result checked with h | h <;> simp [ValueTy, h]
  | binary left right lc rc checked ha hb =>
    obtain ⟨sa, sb⟩ := binaryTy_scalar (ha lc) (hb rc) checked
    rcases binaryTy_result sa sb checked with h | h <;> simp [ValueTy, h]
  | field _ _ _ _ _ scalar => rcases scalar with h | h <;> simp [ValueTy, h]
  | construct _ cons | initializer _ cons => exact absurd (notCons _ _ rfl) (by simp [cons])

end MojoGrimoire.Soundness
