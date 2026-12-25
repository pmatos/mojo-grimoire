import MojoGrimoireProofs.Check.EnvCases
import MojoGrimoireProofs.Soundness.StructPlaces

/-!
The shared grammar can recognize an explicit initializer without depending on
the soundness proof for function calls. Ordinary calls here only consult a
signature. A recursive construction tests the arguments against the current
parameter list and never unfolds the same initializer again.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a call of `f` runs no code of a struct, and no internal operation of
the model. A function of the standard library that some types do not fit
(`Check.unfitSig`) is excluded unless the program declares its own of that name. -/
def opFree (prog : Program) (f : Name) : Bool :=
  structFree prog f && (ordinaryName f && ((unfitSig f).isNone || (findCallee prog f).isSome))

/-- The receiver and the borrowed structs whose scalar fields can be read. -/
def initializerPlaces (prog : Program) (name : Name) (ps : List Param) : List (Name × Ty) :=
  ("self", .struct name) :: ((ps.filter (structParam prog)).map fun p => (p.name, p.ty))

/-- The ordinary parameters of an effectful initializer have source names. -/
def initializerParams (prog : Program) (ps : List Param) : Bool :=
  ps.all fun p => (scalarParam p || structParam prog p) && !isTempName p.name

/-- Only a borrowed parameter or one of its struct fields may be forwarded.
The receiver itself can still contain uninitialized fields. -/
def initializerBorrow (prog : Program) (name : Name) (ps : List Param) (a : Expr) : Bool :=
  forwardPlace prog (initializerPlaces prog name ps) a && match a with
    | .place p => placeRoot p != some "self"
    | _ => false

/-- Each forwarded argument must have a corresponding read-only struct parameter. -/
def initializerForward (prog : Program) (name : Name) (ps : List Param) : List Expr → List Param → Bool
  | [], _ => true
  | a :: rest, params => (!initializerBorrow prog name ps a || params.head?.any (structParam prog)) &&
      initializerForward prog name ps rest params.tail

/-- No field is passed directly to a mutable parameter. -/
def initializerActuals (args : List Expr) (ps : List Param) : Bool :=
  (args.zip ps).all fun (a, p) => p.conv != .mutable || !(a matches .place (.field ..))

mutual
/-- Scalar expressions may read fields of the receiver and borrowed parameters
and pass borrows to ordinary functions. -/
def initializerExpr (prog : Program) (name : Name) (ps : List Param) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => ((initializerPlaces prog name ps).lookup x).isNone
  | .place p => fieldRead prog (initializerPlaces prog name ps) p
  | .unary op a => noCast op && initializerExpr prog name ps a
  | .binary _ a b => initializerExpr prog name ps a && initializerExpr prog name ps b
  | .call f args => ((initializerPlaces prog name ps).lookup f).isNone && opFree prog f &&
      (findCallee prog f).any (fun fd => initializerActuals args fd.params &&
        initializerForward prog name ps args fd.params) &&
      initializerArgs prog name ps args
  | _ => false

/-- The arguments of a nested call or recursive construction are scalar
expressions or borrowed struct places. -/
def initializerArgs (prog : Program) (name : Name) (ps : List Param) : List Expr → Bool
  | [] => true
  | a :: rest => (initializerExpr prog name ps a || initializerBorrow prog name ps a) &&
      initializerArgs prog name ps rest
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

/-- An ordinary struct built field by field from integers, Booleans and
other structs, none with origins in its type, which is neither passed in registers nor one that can be
printed: what `constructs` asks of a struct with no initializer. -/
def fieldwiseStruct (prog : Program) (f : Name) (sd : StructDecl) : Bool :=
  (f != "len" && ordinaryName f) && (calleeMethod f).isNone && !sd.registerPassable &&
    (!printable prog (.struct f) && !ownMembers f) && sd.init.isNone && (sd.fieldwiseInit && (refOrigins prog f).isEmpty) &&
    sd.fields.all fun d => (d.2 == .int || d.2 == .bool || (d.2 matches .struct _)) && !isTypeValueTy d.2 && !holdsPointer d.2

/-- A source other than a scalar expression can construct a struct field
when the receiver is known empty. Only fieldwise construction from atoms
is allowed here, even when other calls can use explicit initializers. -/
def initializerSource (prog : Program) (name : Name) (ps : List Param) (fresh : Bool) (t : Ty) (e : Expr) : Bool :=
  initializerAtom ps t e ||
    ((t == .int || t == .bool) && initializerParams prog ps && initializerExpr prog name ps e) ||
    match e with
    | .place p => (t == .int || t == .bool) && initializerField prog name p == some t
    | .call f args => fresh && t == .struct f && ((initializerPlaces prog name ps).lookup f).isNone && (findStruct prog f).any fun sd =>
        fieldwiseStruct prog f sd && args.length == sd.fields.length &&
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
    f == name && initializerParams prog ps && initializerArgs prog name ps args &&
      initializerForward prog name ps args ps && initializerActuals args ps &&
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
