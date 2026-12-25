import MojoGrimoireProofs.Soundness.InitializerGrammar

/-! Scalar operands of the shared grammar may use an ordinary scalar
local, read a known list element, read a scalar struct field, or call a
function with arguments of the same fragment. A struct may be constructed
as an argument when its fields and constructor meet the same restrictions.
A call can also pass a read-only struct parameter or a struct field
of that parameter to another read-only struct parameter. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- The two kinds of construction admitted as arguments. Fieldwise
construction takes owned fields, and its struct has no origin parameters. An explicit initializer takes the
parameters following its receiver and has a body of the initializer grammar.
The struct is neither passed in registers nor one that can be printed. -/
def constructs (prog : Program) (f : Name) : Bool :=
  (f != "len" && ordinaryName f) && (calleeMethod f).isNone && (prog.structs.find? (·.name == f)).any fun sd =>
    !sd.registerPassable && (!printable prog (.struct f) && !ownMembers f) && match sd.init with
    | none => (sd.fieldwiseInit && (refOrigins prog f).isEmpty) &&
        sd.fields.all fun d => (d.2 == .int || d.2 == .bool || (d.2 matches .struct _)) && !isTypeValueTy d.2 && !holdsPointer d.2
    | some fd => initializerEligible prog sd fd

/-- Only ordinary functions and explicit initializers take forwarded borrows.
The receiver itself is allocated by the call. -/
def borrowParams (prog : Program) (f : Name) : List Param :=
  match findStruct prog f with
  | some sd => (sd.init.map (·.params.tail)).getD []
  | none => ((findCallee prog f).map (·.params)).getD []

mutual
/-- The expressions of the fragment in a function whose struct parameters
are `P`, where a scalar value goes: a literal, a variable that is no
struct parameter, a field read, a call of a function of the program, or of
the standard library's `len`, with arguments of the fragment, or an
operator on expressions of the fragment. A list element is a named
variable with an index expression of the fragment. -/
def opExpr (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => (P.lookup x).isNone
  | .place (.index (.var x) i) => (P.lookup x).isNone && opExpr prog P i
  | .place p => fieldRead prog P p
  | .call f args => (P.lookup f).isNone && opFree prog f && opActuals prog P args (borrowParams prog f)
  | .unary op a => noCast op && opExpr prog P a
  | .binary _ a b => opExpr prog P a && opExpr prog P b
  | _ => false

/-- An argument of a call or of a construction: an expression of the
fragment, or a construction of a struct of the fragment whose arguments
are arguments of the fragment. -/
def opArg (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .call f args =>
    if constructs prog f then
      (P.lookup f).isNone && opActuals prog P args (borrowParams prog f) &&
        noElementMut args (borrowParams prog f)
    else opExpr prog P (.call f args)
  | e => opExpr prog P e

/-- The arguments of a call or of a construction. -/
def opArgs (prog : Program) (P : List (Name × Ty)) : List Expr → Bool
  | [] => true
  | a :: rest => opArg prog P a && opArgs prog P rest

/-- Function arguments may also forward a struct borrow where the
corresponding parameter takes a struct by reference. -/
def opActuals (prog : Program) (P : List (Name × Ty)) : List Expr → List Param → Bool
  | [], _ => true
  | a :: rest, params =>
    (opArg prog P a || (params.head?.any (structParam prog) && forwardPlace prog P a)) &&
      opActuals prog P rest params.tail
end

/-- Arguments without forwarded borrows fit any parameter list. -/
theorem opActuals_of_args {prog P args} (h : opArgs prog P args = true) (params : List Param) :
    opActuals prog P args params = true := by
  induction args generalizing params with
  | nil => simp [opActuals]
  | cons a rest ih =>
    simp only [opArgs, Bool.and_eq_true] at h
    simp [opActuals, h.1, ih h.2]

/-- Without parameters, as for a built-in or a constructor, no argument
can be a forwarded borrow. -/
theorem opActuals_nil (prog : Program) (P : List (Name × Ty)) (args : List Expr) :
    opActuals prog P args [] = opArgs prog P args := by
  induction args with
  | nil => simp [opActuals, opArgs]
  | cons a rest ih => simp [opActuals, opArgs, ih]

/-- The first argument is an ordinary argument or borrows a place. -/
theorem opActuals_cons {prog P a rest params} (h : opActuals prog P (a :: rest) params = true) :
    (opArg prog P a = true ∨ forwardPlace prog P a = true) ∧ opActuals prog P rest params.tail = true := by
  simp only [opActuals, Bool.and_eq_true, Bool.or_eq_true] at h
  exact ⟨h.1.imp_right And.right, h.2⟩

/-- A print statement also accepts literal text as a whole argument. -/
def opPrintExpr (prog : Program) (P : List (Name × Ty)) (e : Expr) : Bool :=
  opExpr prog P e || (e matches .str _)

/-- A printed argument is a scalar expression or a string literal. -/
theorem opPrintExpr_iff {prog : Program} {P : List (Name × Ty)} {e : Expr} :
    opPrintExpr prog P e = true ↔ opExpr prog P e = true ∨ ∃ text, e = .str text := by
  cases e <;> simp [opPrintExpr]

/-- The arguments are in the fragment when each one is. -/
theorem opArgs_eq_all (prog : Program) (P : List (Name × Ty)) (args : List Expr) :
    opArgs prog P args = args.all (opArg prog P) := by
  induction args with
  | nil => simp [opArgs]
  | cons a rest ih => simp [opArgs, ih]

/-- A function of the program that runs no code of a struct is no
construction. -/
theorem constructs_free {prog : Program} {f : Name} (free : structFree prog f = true) :
    constructs prog f = false := by
  have none : calleeStruct prog f = none := by simpa [structFree] using (Bool.and_eq_true_iff.mp free).1
  cases named : ordinaryName f with
  | false => simp [constructs, named]
  | true =>
    have own := (ordinaryName_callee named).unheld
    rw [(ordinaryName_callee named).struct] at none
    have undeclared : prog.structs.find? (·.name == f) = Option.none := by
      cases first : prog.structs.find? (·.name == f) with
      | none => rfl
      | some sd => rw [Declares.found ⟨first, own⟩] at none; cases none
    simp [constructs, undeclared]

/-- An argument of the fragment is no transfer `q^`. -/
theorem opArg_not_transfer {prog : Program} {P : List (Name × Ty)} {a : Expr}
    (h : opArg prog P a = true) : ∀ p, a ≠ .transfer p := by
  intro p heq
  subst heq
  simp [opArg, opExpr] at h

/-- An expression of the fragment is an argument of it. -/
theorem opArg_of_expr {prog : Program} {P : List (Name × Ty)} {e : Expr}
    (h : opExpr prog P e = true) : opArg prog P e = true := by
  cases e with
  | call f args =>
    have free : structFree prog f = true := by simp only [opExpr, opFree, Bool.and_eq_true] at h; exact h.1.2.1
    simp [opArg, constructs_free free, h]
  | _ => simpa [opArg] using h

/-- A construction of the fragment names no method. -/
theorem calleeMethod_constructs {prog : Program} {f : Name} (h : constructs prog f = true) :
    calleeMethod f = none := by
  simp only [constructs, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1.2

/-- No construction of the fragment is named `len`. -/
theorem constructs_len {prog : Program} {f : Name} (h : constructs prog f = true) : f ≠ "len" := by
  simp only [constructs, Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.1.1

/-- A construction of the fragment is no internal operation of the model. -/
theorem constructs_ordinary {prog : Program} {f : Name} (h : constructs prog f = true) : OrdinaryCallee f := by
  simp only [constructs, Bool.and_eq_true] at h
  exact ordinaryName_callee h.1.1.2

/-- No call of the fragment is an internal operation of the model. -/
theorem opArg_ordinary {prog : Program} {P : List (Name × Ty)} {f : Name} {args : List Expr}
    (h : opArg prog P (.call f args) = true) : OrdinaryCallee f := by
  simp only [opArg] at h
  split at h
  · next cons => exact constructs_ordinary cons
  · simp only [opExpr, opFree, Bool.and_eq_true] at h
    exact ordinaryName_callee h.1.2.2.1

/-- A call of the fragment that constructs nothing finds a function of the
program, when the standard library has one of that name for some types. -/
theorem opArg_fits {prog : Program} {P : List (Name × Ty)} {f : Name} {args : List Expr}
    (h : opArg prog P (.call f args) = true) (free : structFree prog f = true) :
    findCallee prog f = none → unfitSig f = none := by
  intro missing
  simp only [opArg] at h
  split at h
  · next cons => rw [constructs_free free] at cons; cases cons
  · simp only [opExpr, opFree, Bool.and_eq_true, missing] at h
    simpa using h.1.2.2.2

end MojoGrimoire.Soundness
