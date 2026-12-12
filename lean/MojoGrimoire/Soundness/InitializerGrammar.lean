import MojoGrimoire.Soundness.StructPlaces

/-!
The shared grammar can recognize an explicit initializer without depending on
the soundness proof for function calls. Ordinary calls here only consult a
signature. A recursive construction tests the arguments against the current
parameter list and never unfolds the same initializer again.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Only scalar parameters with ordinary names may accompany an effectful source. -/
def initializerScalars (ps : List Param) : Bool :=
  ps.all fun p => scalarParam p && !isTempName p.name

/-- No field is passed directly to a mutable parameter. -/
def initializerActuals (args : List Expr) (ps : List Param) : Bool :=
  (args.zip ps).all fun (a, p) => p.conv != .mutable || !(a matches .place (.field ..))

mutual
/-- Scalar expressions may call ordinary functions and read fields of the receiver. -/
def initializerExpr (prog : Program) (name : Name) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => x != "self"
  | .place p => fieldRead prog [("self", .struct name)] p
  | .unary _ a => initializerExpr prog name a
  | .binary _ a b => initializerExpr prog name a && initializerExpr prog name b
  | .call f args => f != "self" && structFree prog f &&
      (findCallee prog f).any (fun fd => initializerActuals args fd.params) &&
      initializerArgs prog name args
  | _ => false

/-- The arguments of a nested call or recursive construction. -/
def initializerArgs (prog : Program) (name : Name) : List Expr → Bool
  | [] => true
  | a :: rest => initializerExpr prog name a && initializerArgs prog name rest
end

/-- A literal or a scalar parameter of the destination type. -/
def initializerAtom (ps : List Param) (t : Ty) : Expr → Bool
  | .int _ => t == .int
  | .bool _ => t == .bool
  | .place (.var x) => ps.any fun p => p.name == x && p.ty == t && scalarParam p
  | _ => false

/-- The declared type of a nonempty field path of the receiver. -/
def initializerField (prog : Program) (name : Name) : Place → Option Ty
  | p@(.field ..) => if placeRoot p == some "self" then pathTy prog (.struct name) p else none
  | _ => none

/-- A source other than a scalar expression can construct a struct field
when the receiver is known empty. Only fieldwise construction from atoms
is allowed here, even when other calls can use explicit initializers. -/
def initializerSource (prog : Program) (name : Name) (ps : List Param) (fresh : Bool) (t : Ty) (e : Expr) : Bool :=
  initializerAtom ps t e ||
    ((t == .int || t == .bool) && initializerScalars ps && initializerExpr prog name e) ||
    match e with
    | .place p => (t == .int || t == .bool) && initializerField prog name p == some t
    | .call f args => fresh && t == .struct f && (findStruct prog f).any fun sd =>
        sd.init.isNone && sd.fieldwiseInit && args.length == sd.fields.length &&
          (args.zip (sd.fields.map (·.2))).all fun (a, u) => initializerAtom ps u a
    | _ => false

/-- A write to a parameter leaves the receiver alone. A field write, a
join and a loop each end the guarantee of an empty receiver. Statements
after returns must still belong to the same grammar. -/
def initializerBlock (prog : Program) (name : Name) (ps : List Param) : Bool → List Stmt → Bool
  | _, [] => true
  | fresh, .ret none :: rest => initializerBlock prog name ps fresh rest
  | fresh, .ret (some (.copy (.var x))) :: rest =>
    (x == "self" || ps.any (fun p => p.conv == .read && p.name == x && p.ty == .struct name)) &&
      initializerBlock prog name ps fresh rest
  | fresh, .ret (some (.call f args)) :: rest =>
    f == name && initializerScalars ps && initializerArgs prog name args && initializerActuals args ps &&
      initializerBlock prog name ps fresh rest
  | fresh, .assign (.var x) e :: rest =>
    ps.any (fun p => p.name == x && p.conv == .mutable && scalarParam p &&
      initializerSource prog name ps fresh p.ty e) && initializerBlock prog name ps fresh rest
  | fresh, .assign p e :: rest =>
    (initializerField prog name p).any (fun t => initializerSource prog name ps fresh t e) &&
      initializerBlock prog name ps false rest
  | fresh, .ifElse c yes no :: rest =>
    initializerSource prog name ps fresh .bool c &&
      initializerBlock prog name ps fresh yes && initializerBlock prog name ps fresh no &&
      initializerBlock prog name ps false rest
  | _, .whileLoop c body :: rest =>
    initializerSource prog name ps false .bool c && initializerBlock prog name ps false body &&
      initializerBlock prog name ps false rest
  | _, _ => false

/-- An explicit initializer with the receiver first, then scalar or borrowed
struct parameters. A struct without fields is already whole on entry. -/
def initializerEligible (prog : Program) (sd : StructDecl) (fd : FunDecl) : Bool :=
  fd.name == "__init__" &&
    fd.params.head?.any (fun p => p.conv == .out && p.name == "self" && p.ty == .struct sd.name) &&
    fd.params.tail.all (fun p => scalarParam p || structParam prog p) &&
    initializerBlock prog sd.name fd.params.tail (!sd.fields.isEmpty) fd.body

theorem initializerEligible_parts {prog : Program} {sd : StructDecl} {fd : FunDecl}
    (h : initializerEligible prog sd fd = true) :
    fd.name = "__init__" ∧ fd.params = ⟨.out, "self", .struct sd.name⟩ :: fd.params.tail ∧
      (∀ p ∈ fd.params.tail, scalarParam p = true ∨ structParam prog p = true) := by
  simp only [initializerEligible, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨named, ⟨⟨conv, x, t⟩, head, ⟨⟨rfl, rfl⟩, rfl⟩⟩⟩, params⟩, _⟩ := h
  refine ⟨named, ?_, params⟩
  cases eq : fd.params <;> simp_all

end MojoGrimoire.Soundness
