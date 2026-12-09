import MojoGrimoire.Soundness.ListFragment

/-!
The list names of a function determine where its shared operand grammar
can use list locals. A list name can be the base of an element read or
an argument of the standard library's `len`. An element can be read by
an argument of a call but cannot be passed to a `mut` parameter.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- No element of a list is the actual argument of a `mut` parameter. -/
def opNoElemMut (prog : Program) (f : Name) (args : List Expr) : Bool :=
  (findCallee prog f).all fun fd => (args.zip fd.params).all fun (a, prm) =>
    prm.conv != .mutable || !(a matches .place (.index ..))

/-- Every mutable actual argument is some expression other than a list
subscript. -/
def NoMutableElement (args : List Expr) (params : List Param) : Prop :=
  ∀ a prm, (a, prm) ∈ args.zip params → prm.conv = .mutable → ∀ p i, a ≠ .place (.index p i)

/-- The list-use check excludes a mutable element for the found callee. -/
theorem opNoElemMut_for {prog : Program} {f : Name} {args : List Expr} {fd : FunDecl}
    (checked : opNoElemMut prog f args = true) (found : findCallee prog f = some fd) :
    NoMutableElement args fd.params := by
  intro a prm mem conv p i eq
  rw [opNoElemMut, Option.all_eq_true] at checked
  have all := checked fd found
  have arg := List.all_eq_true.mp all (a, prm) mem
  simp [eq, conv] at arg

/-- When every parameter is owned, there is no mutable argument. -/
theorem NoMutableElement.owned {args : List Expr} {params : List Param}
    (owned : ∀ prm ∈ params, prm.conv = .owned) : NoMutableElement args params := by
  intro a prm mem conv
  rw [owned prm (List.of_mem_zip mem).2] at conv
  cases conv

/-- The standard library's `len` called with a single variable. -/
def opBuiltinLen (prog : Program) (f : Name) (args : List Expr) : Bool :=
  f == "len" && (findCallee prog "len").isNone && args matches [.place (.var _)]

mutual
/-- Where an expression of the shared operand grammar can name a list:
only as the base of an element or as the argument of the standard
library's `len`. Elements are not passed `mut`. -/
def opListUses (prog : Program) (L : List Name) : Expr → Bool
  | .place (.var x) => !L.contains x
  | .place (.index (.var x) i) => L.contains x && opListUses prog L i
  | .call f args => opBuiltinLen prog f args || opNoElemMut prog f args && opListUsesArgs prog L args
  | .unary _ a => opListUses prog L a
  | .binary _ a b => opListUses prog L a && opListUses prog L b
  | _ => true

/-- Each argument uses list variables where the shared operand grammar
allows them. -/
def opListUsesArgs (prog : Program) (L : List Name) : List Expr → Bool
  | [] => true
  | e :: es => opListUses prog L e && opListUsesArgs prog L es
end

/-- Each argument has the right list uses when all arguments do. -/
theorem opListUsesArgs_eq_all (prog : Program) (L : List Name) (es : List Expr) :
    opListUsesArgs prog L es = es.all (opListUses prog L) := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [opListUsesArgs, ih]

/-- Arguments of which none is an element pass no element to a `mut`
parameter. -/
theorem opNoElemMut_noElem {prog : Program} {f : Name} {args : List Expr}
    (h : ∀ a ∈ args, ∀ p i, a ≠ .place (.index p i)) : opNoElemMut prog f args = true := by
  unfold opNoElemMut
  rw [Option.all_eq_true]
  intro fd _
  rw [List.all_eq_true]
  rintro ⟨a, prm⟩ mem
  have ha := h a (List.of_mem_zip mem).1
  cases a with
  | place p => cases p <;> first | exact absurd rfl (ha _ _) | simp
  | _ => simp

/-- An argument of scalar grammar is never an indexed place. -/
theorem opNoElemMut_scalar {prog : Program} {f : Name} {args : List Expr}
    (h : scalarArgs args = true) : opNoElemMut prog f args = true := by
  rw [scalarArgs_eq_all, List.all_eq_true] at h
  apply opNoElemMut_noElem
  rintro _ mem p i rfl
  simpa [scalarExpr] using h _ mem

mutual
/-- A scalar expression that avoids naming list locals except in the
library's `len` uses them within the shared operand grammar. -/
theorem opListUses_of_scalar {prog : Program} {L : List Name} : ∀ (e : Expr),
    scalarExpr e = true → avoids prog L e = true → opListUses prog L e = true
  | .int _, _, _ | .bool _, _, _ => rfl
  | .place (.var _), _, avoid => avoid
  | .call f args, scalar, avoid => by
    simp only [avoids, Bool.or_eq_true] at avoid
    rcases avoid with len | elems
    · rw [opListUses, Bool.or_eq_true]
      exact .inl len
    · simp [opListUses, opNoElemMut_scalar (scalarCall_args scalar),
        opListUsesArgs_of_scalar args (scalarCall_args scalar) elems]
  | .unary op a, scalar, avoid =>
    opListUses_of_scalar a (by simpa [scalarExpr] using scalar) (by simpa [avoids] using avoid)
  | .binary op a b, scalar, avoid => by
    simp only [scalarExpr, avoids, Bool.and_eq_true] at scalar avoid
    simp [opListUses, opListUses_of_scalar a scalar.1 avoid.1, opListUses_of_scalar b scalar.2 avoid.2]
  | .str _, scalar, _ | .place (.field ..), scalar, _ | .place (.index ..), scalar, _
  | .place (.transferred _), scalar, _ | .transfer _, scalar, _ | .copy _, scalar, _ | .method .., scalar, _
  | .list .., scalar, _ | .listInit .., scalar, _ | .withDrops .., scalar, _ | .temp .., scalar, _ => by
    simp [scalarExpr] at scalar

/-- Arguments of the scalar grammar that avoid list locals also use them
within the shared operand grammar. -/
theorem opListUsesArgs_of_scalar {prog : Program} {L : List Name} : ∀ (args : List Expr),
    scalarArgs args = true → avoidsList prog L args = true → opListUsesArgs prog L args = true
  | [], _, _ => rfl
  | a :: args, scalar, avoid => by
    simp only [scalarArgs, avoidsList, Bool.and_eq_true] at scalar avoid
    simp [opListUsesArgs, opListUses_of_scalar a scalar.1 avoid.1, opListUsesArgs_of_scalar args scalar.2 avoid.2]
end

end MojoGrimoire.Soundness
