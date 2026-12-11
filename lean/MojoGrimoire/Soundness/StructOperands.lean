import MojoGrimoire.Soundness.ListUseGrammar

/-! Scalar operands of the shared grammar may use an ordinary scalar
local, read a known list element, read a scalar struct field, or call a
function with arguments of the same fragment. A struct may be constructed
as an argument when its fields and constructor meet the same restrictions.
A call can also pass a read-only struct parameter or a struct field
of that parameter to another read-only struct parameter. -/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- Whether a call of `f` constructs a struct of the fragment: a struct of
the program, `@fieldwise_init`, with no `__init__`, not used by value,
whose fields are `Int`s, `Bool`s or structs, and whose name names no
method and is not `len`, so that no construction takes a list. -/
def constructs (prog : Program) (f : Name) : Bool :=
  f != "len" && (calleeMethod f).isNone && (findStruct prog f).any fun sd =>
    sd.fieldwiseInit && sd.init.isNone && !sd.registerPassable &&
      sd.fields.all fun d => d.2 == .int || d.2 == .bool || d.2 matches .struct _

/-- A `read` parameter of a struct type of the program that is not used by
value. -/
def structParam (prog : Program) (prm : Param) : Bool :=
  prm.conv == .read && match prm.ty with
    | .struct s => (findStruct prog s).any (!·.registerPassable)
    | _ => false

/-- The `read` struct parameters of the function `fd`, each with its type. -/
def structParams (prog : Program) (fd : FunDecl) : List (Name × Ty) :=
  (fd.params.filter (structParam prog)).map fun prm => (prm.name, prm.ty)

/-- The variable that a place of fields starts from. -/
def placeRoot : Place → Option Name
  | .var x => some x
  | .field q _ => placeRoot q
  | _ => none

/-- The type of the place of fields `p` whose variable has the type `t`:
each field is one that the struct of the type before it declares. -/
def pathTy (prog : Program) (t : Ty) : Place → Option Ty
  | .var _ => some t
  | .field q f => match pathTy prog t q with
    | some (.struct s) => (findStruct prog s).bind (fieldTy · f)
    | _ => none
  | _ => none

/-- Whether the place `p` reads an `Int` or a `Bool` field of one of the
struct parameters `P`, through any number of fields. -/
def fieldRead (prog : Program) (P : List (Name × Ty)) : Place → Bool
  | p@(.field ..) => match placeRoot p with
    | some x => match P.lookup x with
      | some t => (pathTy prog t p).any fun u => u == .int || u == .bool
      | none => false
    | none => false
  | _ => false

/-- A struct parameter or one of its struct fields, for forwarding. -/
def forwardPlace (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .place p => (placeRoot p).any fun x => (P.lookup x).any fun t =>
      (pathTy prog t p).any fun u => (u matches .struct _)
  | _ => false

/-- Only ordinary functions take forwarded borrows. -/
def borrowParams (prog : Program) (f : Name) : List Param :=
  if constructs prog f then [] else ((findCallee prog f).map (·.params)).getD []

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
  | .call f args => (P.lookup f).isNone && structFree prog f && opActuals prog P args (borrowParams prog f)
  | .unary _ a => opExpr prog P a
  | .binary _ a b => opExpr prog P a && opExpr prog P b
  | _ => false

/-- An argument of a call or of a construction: an expression of the
fragment, or a construction of a struct of the fragment whose arguments
are arguments of the fragment. -/
def opArg (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .call f args =>
    if constructs prog f then (P.lookup f).isNone && opArgs prog P args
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
  have none : findStruct prog f = none := by simpa [structFree] using (Bool.and_eq_true_iff.mp free).1
  simp [constructs, none]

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
    have free : structFree prog f = true := by simp only [opExpr, Bool.and_eq_true] at h; exact h.1.2
    simp [opArg, constructs_free free, h]
  | _ => simpa [opArg] using h

mutual
/-- A scalar expression whose calls run no code of a struct is an
expression of the fragment in a function with no struct parameters. -/
theorem opExpr_of_scalar {prog : Program} : (e : Expr) → scalarExpr e = true →
    callsFree prog e = true → opExpr prog [] e = true
  | .int _, _, _ | .bool _, _, _ | .place (.var _), _, _ => by simp [opExpr]
  | .call f args, scalar, free => by
    simp only [callsFree, Bool.and_eq_true] at free
    simp [opExpr, free.1, List.lookup, opActuals_of_args (opArgs_of_scalar args (scalarCall_args scalar) free.2)]
  | .unary _ a, scalar, free => by simpa [opExpr] using opExpr_of_scalar a scalar free
  | .binary _ a b, scalar, free => by
    simp only [scalarExpr, Bool.and_eq_true] at scalar
    simp only [callsFree, Bool.and_eq_true] at free
    simp [opExpr, opExpr_of_scalar a scalar.1 free.1, opExpr_of_scalar b scalar.2 free.2]
  | .place (.field ..), scalar, _ | .place (.index ..), scalar, _
  | .place (.transferred _), scalar, _ | .str _, scalar, _ | .transfer _, scalar, _
  | .copy _, scalar, _ | .method .., scalar, _ | .list .., scalar, _
  | .listInit .., scalar, _ | .withDrops .., scalar, _ | .temp .., scalar, _ => by
    simp [scalarExpr] at scalar

/-- Scalar arguments whose calls run no code of a struct are arguments of
the fragment in a function with no struct parameters. -/
theorem opArgs_of_scalar {prog : Program} : (args : List Expr) → scalarArgs args = true →
    callsFreeArgs prog args = true → opArgs prog [] args = true
  | [], _, _ => by simp [opArgs]
  | a :: rest, scalar, free => by
    simp only [scalarArgs, Bool.and_eq_true] at scalar
    simp only [callsFreeArgs, Bool.and_eq_true] at free
    simp [opArgs, opArg_of_expr (opExpr_of_scalar a scalar.1 free.1),
      opArgs_of_scalar rest scalar.2 free.2]
end

/-- A construction of the fragment names no method. -/
theorem calleeMethod_constructs {prog : Program} {f : Name} (h : constructs prog f = true) :
    calleeMethod f = none := by
  simp only [constructs, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1.2

/-- No construction of the fragment is named `len`. -/
theorem constructs_len {prog : Program} {f : Name} (h : constructs prog f = true) : f ≠ "len" := by
  simp only [constructs, Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.1

/-- A struct parameter has a struct type. -/
theorem structParam_ty {prog : Program} {prm : Param} (h : structParam prog prm = true) :
    ∃ S, prm.ty = .struct S := by
  simp only [structParam, Bool.and_eq_true] at h
  have ty := h.2
  split at ty
  · exact ⟨_, ‹_›⟩
  · cases ty

/-- A scalar parameter is no struct parameter. -/
theorem structParam_scalar {prog : Program} {prm : Param} (h : scalarParam prm = true) :
    structParam prog prm = false := by
  obtain ⟨-, ty⟩ := scalarParam_parts h
  rcases ty with t | t <;> simp [structParam, t]

/-- A function with scalar parameters has no struct parameters. -/
theorem structParams_scalar {prog : Program} {fd : FunDecl} (h : ∀ prm ∈ fd.params, scalarParam prm = true) :
    structParams prog fd = [] := by
  simp only [structParams, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro prm mem
  simp [structParam_scalar (h prm mem)]

end MojoGrimoire.Soundness
