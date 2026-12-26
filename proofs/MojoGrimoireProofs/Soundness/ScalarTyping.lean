import MojoGrimoireProofs.Check.EnvCases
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

/-- A type that a value of the scalar fragment has: `Int`, `Bool`, or
`None`, which only a call gives. -/
def ValueTy (t : Ty) : Prop := t = .int ∨ t = .bool ∨ t = .noneType

theorem valueTy_plain {t : Ty} (h : ValueTy t) : holdsPointer t = false := by
  rcases h with rfl | rfl | rfl <;> rfl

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

/-- The expression `e` is no construction of a struct of the fragment. -/
def NotConstruct (prog : Program) (e : Expr) : Prop :=
  ∀ S args, e = .call S args → constructs prog S = false

/-- The variables that the arguments `args` pass to the `mut` parameters
among `params` may be changed where `vars` finds them. -/
def MutChangeable (vars : List VarState) (args : List Expr) (params : List Param) : Prop :=
  ∀ x ∈ mutNames args params, ∀ v, vars.find? (·.name == x) = some v → v.access.canChange = true

/-- The argument `a` of the parameter `prm`, when `prm` is `mut` and `a` a
variable, is a variable that may be changed where `vars` finds it. -/
def MutArgChangeable (vars : List VarState) (a : Expr) (prm : Param) : Prop :=
  prm.conv = .mutable → ∀ x, a = .place (.var x) → ∀ v, vars.find? (·.name == x) = some v →
    v.access.canChange = true

/-- The variables passed to `mut` parameters may be changed when each
argument that is a variable passed to a `mut` parameter may be. -/
theorem MutChangeable.of_args {vars : List VarState} :
    ∀ {args : List Expr} {params : List Param}, (∀ a prm, (a, prm) ∈ args.zip params → MutArgChangeable vars a prm) →
    MutChangeable vars args params
  | a :: args, prm :: prms, h => by
    intro x mem v found
    simp only [mutNames, List.mem_append] at mem
    rcases mem with here | there
    · by_cases conv : prm.conv = .mutable
      · simp only [conv, beq_self_eq_true, ite_true] at here
        split at here
        · rename_i y
          simp only [List.mem_singleton] at here
          subst here
          exact h _ _ (by simp) conv _ rfl v found
        · simp at here
      · simp [conv] at here
    · exact of_args (fun b q m => h b q (by simp [m])) x there v found
  | [], _, _ | _ :: _, [], _ => by intro x mem; simp [mutNames] at mem

/-- The variable that the name `x` reaches where `vars` finds it: the
variable that a reference into one whole variable points into, or `x`
itself. -/
def varRoot (vars : List VarState) (x : Name) : Name :=
  match vars.find? (·.name == x) with
  | some v => match v.access with
    | .alias [.var y] _ _ _ => y
    | _ => x
  | none => x

/-- A reference into the whole variable `y` reaches `y`. -/
theorem varRoot_alias {vars : List VarState} {x y : Name} {v : VarState} {os ss m tmp}
    (found : vars.find? (·.name == x) = some v) (access : v.access = .alias os ss m tmp)
    (whole : os = [.var y]) : varRoot vars x = y := by
  subst whole
  simp [varRoot, found, access]

namespace ScalarCheck

/-- The variable that `vars` finds for the name `x`, if any, is no
reference bound with `ref`. -/
def PlainVar (vars : List VarState) (x : Name) : Prop :=
  ∀ v, vars.find? (·.name == x) = some v → ∀ os ss m tmp, v.access ≠ .alias os ss m tmp

/-- A variable that is no reference reaches itself. -/
theorem PlainVar.root {vars : List VarState} {x : Name} (plain : PlainVar vars x) : varRoot vars x = x := by
  unfold varRoot
  cases found : vars.find? (·.name == x) with
  | none => rfl
  | some v =>
    have h := plain v found
    simp only
    split
    · rename_i y ss m tmp access
      exact absurd access (h _ _ _ _)
    · rfl

end ScalarCheck

/-- A variable that may be changed is no `read` parameter. -/
theorem canChange_readOnly {a : Access} (h : a.canChange = true) : a ≠ .readOnly := by
  rintro rfl
  cases h

/-- A read-only struct argument forwarded from a read-only parameter.
The empty field path passes the parameter itself. -/
def Forwarded (prog : Program) (vars : List VarState) (a : Expr) (prm : Param) : Prop :=
  structParam prog prm = true ∧ ∃ p x v, a = .place p ∧ placeRoot p = some x ∧
    vars.find? (·.name == x) = some v ∧ v.access = .readOnly ∧
    (∃ S, v.ty = .struct S) ∧ pathTy prog v.ty p = some prm.ty

/-- An expression whose operands type-check in the scalar context of the
program `prog`. Each variable it reads is no reference, or a reference
to an `Int` or a `Bool` into a whole variable, and when `strict` holds
it, or the variable a reference points into, is initialized. A call has
its function's result type, no variable hides the function, and it
passes one argument of each parameter's type, either a forwarded borrow
or an expression with its own derivation. The argument of a `mut`
parameter is a variable that may be changed, and no two of them reach the
same variable. A call of `len` when the program declares no function of
that name is the standard library's `len` of an `Int`, a SIMD vector of
width one, or of a list variable: an `Int`. -/
inductive ScalarTypedAs (prog : Program) (strict : Prop) (vars : List VarState) : Expr → Ty → Prop where
  | int (n : Int) : ScalarTypedAs prog strict vars (.int n) .int
  | bool (b : Bool) : ScalarTypedAs prog strict vars (.bool b) .bool
  | var {x v} (found : vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
      (scalar : v.ty = .int ∨ v.ty = .bool) (init : strict → initialized v.uninit [] = true) :
      ScalarTypedAs prog strict vars (.place (.var x)) v.ty
  | refVar {x v y ss m} (found : vars.find? (·.name == x) = some v)
      (access : v.access = .alias [.var y] ss m false) (scalar : v.ty = .int ∨ v.ty = .bool)
      (init : strict → ∀ w, vars.find? (·.name == y) = some w → initialized w.uninit [] = true) :
      ScalarTypedAs prog strict vars (.place (.var x)) v.ty
  | elem {x v u i} (found : vars.find? (·.name == x) = some v) (access : ScalarAccess v.access)
      (list : v.ty = .list u)
      (scalar : u = .int ∨ u = .bool) (init : strict → initialized v.uninit [] = true)
      (index : ScalarTypedAs prog strict vars i .int) :
      ScalarTypedAs prog strict vars (.place (.index (.var x) i)) u
  | call {f fd args} (callee : ScalarCallee prog f fd) (unbound : vars.find? (·.name == f) = none)
      (result : ValueTy fd.result) (arity : args.length = fd.params.length)
      (typed : ∀ a prm, (a, prm) ∈ args.zip fd.params →
        ¬ Forwarded prog vars a prm → ScalarTypedAs prog strict vars a prm.ty)
      (places : ∀ a prm, (a, prm) ∈ args.zip fd.params → prm.conv = .mutable → ∃ x, a = .place (.var x))
      (exclusive : ((mutNames args fd.params).map (varRoot vars)).Nodup)
      (changeable : MutChangeable vars args fd.params) :
      ScalarTypedAs prog strict vars (.call f args) fd.result
  | len {a} (free : structFree prog "len" = true) (builtin : findCallee prog "len" = none) (unbound : vars.find? (·.name == "len") = none)
      (arg : ScalarTypedAs prog strict vars a .int) : ScalarTypedAs prog strict vars (.call "len" [a]) .int
  | lenList {x v u} (free : structFree prog "len" = true) (builtin : findCallee prog "len" = none)
      (unbound : vars.find? (·.name == "len") = none) (found : vars.find? (·.name == x) = some v)
      (access : ScalarAccess v.access) (list : v.ty = .list u) (init : strict → initialized v.uninit [] = true) :
      ScalarTypedAs prog strict vars (.call "len" [.place (.var x)]) .int
  | print {args types} (free : structFree prog "print" = true) (builtin : findCallee prog "print" = none)
      (unbound : vars.find? (·.name == "print") = none) (arity : types.length = args.length)
      (typed : ∀ a t, (a, t) ∈ args.zip types → ScalarTypedAs prog strict vars a t)
      (scalar : ∀ t ∈ types, t = .int ∨ t = .bool) :
      ScalarTypedAs prog strict vars (.call "print" args) .noneType
  | unary {op a ta t} (arg : ScalarTypedAs prog strict vars a ta) (notCons : NotConstruct prog a)
      (plain : noCast op = true) (checked : unaryTy op ta = .ok t) :
      ScalarTypedAs prog strict vars (.unary op a) t
  | binary {op a b ta tb t} (left : ScalarTypedAs prog strict vars a ta)
      (right : ScalarTypedAs prog strict vars b tb) (leftCons : NotConstruct prog a)
      (rightCons : NotConstruct prog b) (notMat : op ≠ .matMul)
      (checked : binaryTy op ta tb = .ok t) : ScalarTypedAs prog strict vars (.binary op a b) t
  | short {op a b t} (left : ScalarTypedAs prog strict vars a t) (leftCons : NotConstruct prog a)
      (decided : shortCircuit op a = true) (still : tempsIn b = []) : ScalarTypedAs prog strict vars (.binary op a b) t
  | field {p x v u} (found : vars.find? (·.name == x) = some v) (root : placeRoot p = some x)
      (param : ((v.access = .readOnly ∨ v.access = .mutable) ∨
        v.access = .constructing ∧ (strict → initialized v.uninit (splitPlace p).2 = true)) ∧
        ∃ S, v.ty = .struct S) (notVar : ∀ y, p ≠ .var y)
      (typed : pathTy prog v.ty p = some u) (scalar : u = .int ∨ u = .bool) :
      ScalarTypedAs prog strict vars (.place p) u
  | construct {S sd args} (found : Check.Declares prog S sd) (cons : constructs prog S = true)
      (noInit : sd.init = none) (unbound : vars.find? (·.name == S) = none) (arity : args.length = sd.fields.length)
      (typed : ∀ a d, (a, d) ∈ args.zip sd.fields → ScalarTypedAs prog strict vars a d.2) :
      ScalarTypedAs prog strict vars (.call S args) (.struct S)
  | initializer {S sd fd args} (found : Check.Declares prog S sd) (cons : constructs prog S = true)
      (init : sd.init = some fd) (eligible : initializerEligible prog sd fd = true)
      (unbound : vars.find? (·.name == S) = none) (arity : args.length = fd.params.tail.length)
      (typed : ∀ a prm, (a, prm) ∈ args.zip fd.params.tail →
        ¬ Forwarded prog vars a prm → ScalarTypedAs prog strict vars a prm.ty)
      (places : ∀ a prm, (a, prm) ∈ args.zip fd.params.tail → prm.conv = .mutable → ∃ x, a = .place (.var x))
      (exclusive : ((mutNames args fd.params.tail).map (varRoot vars)).Nodup)
      (changeable : MutChangeable vars args fd.params.tail) :
      ScalarTypedAs prog strict vars (.call S args) (.struct S)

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
  | var found access scalar init => exact .var found access scalar fun _ => init h
  | refVar found access scalar init => exact .refVar found access scalar fun _ => init h
  | elem found access list scalar init _ ih => exact .elem found access list scalar (fun _ => init h) ih
  | call callee unbound result arity _ places exclusive changeable ih =>
    exact .call callee unbound result arity ih places exclusive changeable
  | len free builtin unbound _ ih => exact .len free builtin unbound ih
  | lenList free builtin unbound found access list init =>
    exact .lenList free builtin unbound found access list fun _ => init h
  | print free builtin unbound arity _ scalar ih => exact .print free builtin unbound arity ih scalar
  | unary _ notCons plain checked ih => exact .unary ih notCons plain checked
  | binary _ _ lc rc notMat checked ih1 ih2 => exact .binary ih1 ih2 lc rc notMat checked
  | short _ lc decided still ih => exact .short ih lc decided still
  | field found root param notVar typed scalar =>
    exact .field found root ⟨param.1.imp_right fun r => ⟨r.1, fun _ => r.2 h⟩, param.2⟩ notVar typed scalar
  | construct found cons noInit unbound arity _ ih => exact .construct found cons noInit unbound arity ih
  | initializer found cons init eligible unbound arity _ places exclusive changeable ih =>
    exact .initializer found cons init eligible unbound arity ih places exclusive changeable

/-- The forms of expression that a derivation types: literals, places,
calls and operators. -/
def exprShape : Expr → Bool
  | .int _ | .bool _ | .place _ | .call .. | .unary .. | .binary .. => true
  | _ => false

/-- A derivation types only literals, places, calls and operators. -/
theorem ScalarTypedAs.shape {prog strict vars e t} (h : ScalarTypedAs prog strict vars e t) :
    exprShape e = true := by
  cases h <;> rfl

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

/-- A unary operator other than a conversion gives a scalar of a scalar. -/
theorem unaryTy_result {op : UnOp} {ta t : Ty} (plain : noCast op = true) (scalar : ta = .int ∨ ta = .bool)
    (checked : unaryTy op ta = .ok t) : t = .int ∨ t = .bool := by
  rcases scalar with rfl | rfl <;> cases op <;> first | (cases plain; done) | (cases checked; decide) | (cases checked; done)

/-- A binary operator on scalars gives a scalar. -/
theorem binaryTy_result {op : BinOp} {ta tb t : Ty} (a : ta = .int ∨ ta = .bool)
    (b : tb = .int ∨ tb = .bool) (checked : binaryTy op ta tb = .ok t) : t = .int ∨ t = .bool := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> cases op <;> first | (cases checked; decide) | cases checked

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
  | unary arg nc plain checked ih =>
    rcases unaryTy_result plain (unaryTy_scalar (ih nc) checked) checked with h | h <;> simp [ValueTy, h]
  | binary left right lc rc _ checked ha hb =>
    obtain ⟨sa, sb⟩ := binaryTy_scalar (ha lc) (hb rc) checked
    rcases binaryTy_result sa sb checked with h | h <;> simp [ValueTy, h]
  | short _ lc _ _ ih => exact ih lc
  | field _ _ _ _ _ scalar => rcases scalar with h | h <;> simp [ValueTy, h]
  | construct _ cons | initializer _ cons => exact absurd (notCons _ _ rfl) (by simp [cons])

/-- The value of a place is a number or a `Bool`, so it holds no pointer. -/
theorem ScalarTypedAs.placePlain {prog : Program} {strict : Prop} {vars : List VarState} {p : Place} {t : Ty}
    (typed : ScalarTypedAs prog strict vars (.place p) t) : holdsPointer t = false := by
  have plain {u : Ty} (scalar : u = .int ∨ u = .bool) : holdsPointer u = false := by
    rcases scalar with rfl | rfl <;> rfl
  cases typed <;> exact plain (by assumption)

end MojoGrimoire.Soundness
