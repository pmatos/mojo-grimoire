import MojoGrimoire.Soundness.Frame
import MojoGrimoire.Soundness.ScalarProgram
import MojoGrimoire.Soundness.ScalarOperators

/-!
The scalar expression typing rules describe the operand and result types
used in the soundness proof. The variable rule uses the executable
checker’s lookup and initialization predicate. The operator rules use
its unary and binary type functions. A call has the result type of the
function it runs, which may be `None`, and each of its arguments the
type of its parameter; a call of `len` that runs the standard library's
`len`, in a program that declares no function of that name, takes an
`Int` or a list variable and has the type `Int`; the operators take only scalars. Where the checker validates
ownership, a variable must be initialized; in unreachable code or in the
type phase it need not be, and the same rules give only the types.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A type that a value of the scalar fragment has: `Int`, `Bool`, or
`None`, which only a call gives. -/
def ValueTy (t : Ty) : Prop := t = .int ∨ t = .bool ∨ t = .noneType

/-- Each element of the second of two lists of the same length is paired
with one of the first. -/
theorem exists_zip_of_mem {α β : Type} {xs : List α} {ys : List β} (len : ys.length = xs.length)
    {y : β} (mem : y ∈ ys) : ∃ x, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have lt : i < (xs.zip ys).length := by simp [List.length_zip]; omega
  exact ⟨xs[i]'(by omega), by simpa using List.getElem_mem (l := xs.zip ys) lt⟩

/-- Each element of the first of two lists of the same length is paired
with one of the second. -/
theorem exists_zip_of_mem_left {α β : Type} {xs : List α} {ys : List β} (len : xs.length = ys.length)
    {x : α} (mem : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have lt : i < (xs.zip ys).length := by simp [List.length_zip]; omega
  exact ⟨ys[i]'(by omega), by simpa using List.getElem_mem (l := xs.zip ys) lt⟩

/-- The variables that the arguments `args` pass to the `mut` parameters
among `params`, in order. -/
def mutNames : List Expr → List Param → List Name
  | a :: args, prm :: prms =>
    (if prm.conv == .mutable then (match a with | .place (.var x) => [x] | _ => []) else []) ++
      mutNames args prms
  | _, _ => []

/-- An expression whose operands type-check in the scalar context of the
program `prog`. Each variable it reads is initialized when `strict` holds.
A call has its function's result type, no variable hides the function,
and it passes one argument of each parameter's type; the argument of a
`mut` parameter is a variable, and no variable is passed to two `mut`
parameters. A call of `len` when the program declares no function of
that name is the standard library's `len` of an `Int`, a SIMD vector of
width one, or of a list variable: an `Int`. -/
inductive ScalarTypedAs (prog : Program) (strict : Prop) (vars : List VarState) : Expr → Ty → Prop where
  | int (n : Int) : ScalarTypedAs prog strict vars (.int n) .int
  | bool (b : Bool) : ScalarTypedAs prog strict vars (.bool b) .bool
  | var {x v} (found : vars.find? (·.name == x) = some v)
      (scalar : v.ty = .int ∨ v.ty = .bool) (init : strict → initialized v.uninit [] = true) :
      ScalarTypedAs prog strict vars (.place (.var x)) v.ty
  | call {f fd args} (callee : ScalarCallee prog f fd) (unbound : vars.find? (·.name == f) = none)
      (result : ValueTy fd.result) (arity : args.length = fd.params.length)
      (typed : ∀ a prm, (a, prm) ∈ args.zip fd.params → ScalarTypedAs prog strict vars a prm.ty)
      (places : ∀ a prm, (a, prm) ∈ args.zip fd.params → prm.conv = .mutable → ∃ x, a = .place (.var x))
      (exclusive : (mutNames args fd.params).Nodup) :
      ScalarTypedAs prog strict vars (.call f args) fd.result
  | len {a} (noStructs : prog.structs = []) (builtin : findCallee prog "len" = none) (unbound : vars.find? (·.name == "len") = none)
      (arg : ScalarTypedAs prog strict vars a .int) : ScalarTypedAs prog strict vars (.call "len" [a]) .int
  | lenList {x v u} (noStructs : prog.structs = []) (builtin : findCallee prog "len" = none)
      (unbound : vars.find? (·.name == "len") = none) (found : vars.find? (·.name == x) = some v)
      (list : v.ty = .list u) (init : strict → initialized v.uninit [] = true) :
      ScalarTypedAs prog strict vars (.call "len" [.place (.var x)]) .int
  | unary {op a ta t} (arg : ScalarTypedAs prog strict vars a ta) (checked : unaryTy op ta = .ok t) :
      ScalarTypedAs prog strict vars (.unary op a) t
  | binary {op a b ta tb t} (left : ScalarTypedAs prog strict vars a ta)
      (right : ScalarTypedAs prog strict vars b tb)
      (checked : binaryTy op ta tb = .ok t) : ScalarTypedAs prog strict vars (.binary op a b) t

/-- An expression whose operands type-check, and whose variables are
initialized, in the scalar context. -/
abbrev ScalarTyped (prog : Program) (vars : List VarState) : Expr → Ty → Prop :=
  ScalarTypedAs prog True vars

/-- Where its condition holds, a derivation initializes every variable it reads. -/
theorem ScalarTypedAs.strict {P : Prop} {prog vars e t} (h : P) (typed : ScalarTypedAs prog P vars e t) :
    ScalarTyped prog vars e t := by
  induction typed with
  | int n => exact .int n
  | bool b => exact .bool b
  | var found scalar init => exact .var found scalar fun _ => init h
  | call callee unbound result arity _ places exclusive ih =>
    exact .call callee unbound result arity ih places exclusive
  | len noStructs builtin unbound _ ih => exact .len noStructs builtin unbound ih
  | lenList noStructs builtin unbound found list init => exact .lenList noStructs builtin unbound found list fun _ => init h
  | unary _ checked ih => exact .unary ih checked
  | binary _ _ checked ih1 ih2 => exact .binary ih1 ih2 checked

/-- A derivation types only expressions of the scalar grammar. -/
theorem ScalarTypedAs.scalarExpr {prog strict vars e t} (h : ScalarTypedAs prog strict vars e t) :
    scalarExpr e = true := by
  induction h with
  | int | bool | var => rfl
  | @call f fd args _ _ _ arity _ _ _ ih =>
    simp only [Soundness.scalarExpr, scalarArgs_eq_all, List.all_eq_true]
    intro a mem
    obtain ⟨prm, hp⟩ := exists_zip_of_mem_left arity mem
    exact ih a prm hp
  | len _ _ _ _ ih => simp [Soundness.scalarExpr, scalarArgs, ih]
  | lenList => rfl
  | unary _ _ ih => exact ih
  | binary _ _ _ ihl ihr => simp [Soundness.scalarExpr, ihl, ihr]

/-- A unary operator takes only a scalar. -/
theorem unaryTy_scalar {op : UnOp} {ta t : Ty} (value : ValueTy ta) (checked : unaryTy op ta = .ok t) :
    ta = .int ∨ ta = .bool := by
  rcases value with h | h | h
  · exact .inl h
  · exact .inr h
  · subst h; cases op <;> cases checked

/-- A binary operator takes only scalars. -/
theorem binaryTy_scalar {op : BinOp} {ta tb t : Ty} (a : ValueTy ta) (b : ValueTy tb)
    (checked : binaryTy op ta tb = .ok t) :
    (ta = .int ∨ ta = .bool) ∧ (tb = .int ∨ tb = .bool) := by
  rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;> cases op <;>
    first | (simp; done) | cases checked | simp [binaryTy] at checked

/-- A unary operator gives a scalar. -/
theorem unaryTy_result {op : UnOp} {ta t : Ty} (checked : unaryTy op ta = .ok t) :
    t = .int ∨ t = .bool := by
  cases op <;> simp only [unaryTy] at checked <;> split at checked <;> cases checked <;> simp

/-- A binary operator on scalars gives a scalar. -/
theorem binaryTy_result {op : BinOp} {ta tb t : Ty} (a : ta = .int ∨ ta = .bool)
    (b : tb = .int ∨ tb = .bool) (checked : binaryTy op ta tb = .ok t) : t = .int ∨ t = .bool := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> cases op <;> cases checked <;> simp

/-- Every derivation in the scalar grammar gives a value type. -/
theorem ScalarTypedAs.valueTy {prog strict vars e t} (h : ScalarTypedAs prog strict vars e t) :
    ValueTy t := by
  induction h with
  | int => exact .inl rfl
  | bool => exact .inr (.inl rfl)
  | var _ t _ => rcases t with h | h <;> simp [ValueTy, h]
  | call _ _ result => exact result
  | len | lenList => exact .inl rfl
  | unary arg checked ih =>
    rcases unaryTy_result checked with h | h <;> simp [ValueTy, h]
  | binary left right checked ha hb =>
    obtain ⟨sa, sb⟩ := binaryTy_scalar ha hb checked
    rcases binaryTy_result sa sb checked with h | h <;> simp [ValueTy, h]

end MojoGrimoire.Soundness
