import MojoGrimoire.Soundness.StructFunctions

/-!
The initializer grammar of the first widening of `StructFunctions`.
It uses the original public rules for parameter types and field paths.
A recursive return inspects the argument list against the same signature,
without descending into the initializer a second time.
-/

namespace MojoGrimoire.Soundness.StructFunctions.v1
open MojoGrimoire.Core MojoGrimoire.Check

/-- A struct parameter or one of its struct fields, for forwarding. -/
def borrow (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .place p => (fieldRoot p).any fun x => (P.lookup x).any fun t =>
      (fieldPathTy prog t p).any fun u => (u matches .struct _)
  | _ => false

/-- The receiver and the borrowed structs whose scalar fields can be read. -/
def places (prog : Program) (name : Name) (ps : List Param) : List (Name × Ty) :=
  ("self", .struct name) :: ((ps.filter (structParam prog)).map fun p => (p.name, p.ty))

/-- The ordinary parameters of an effectful initializer have source names. -/
def ordinaryNames (prog : Program) (ps : List Param) : Bool :=
  ps.all fun p => (scalarParam p || structParam prog p) && !isTempName p.name

/-- Only a borrowed parameter or one of its struct fields may be forwarded.
The receiver itself can still contain uninitialized fields. -/
def forwarded (prog : Program) (name : Name) (ps : List Param) (a : Expr) : Bool :=
  borrow prog (places prog name ps) a && match a with
    | .place p => fieldRoot p != some "self"
    | _ => false

/-- Each forwarded argument must have a corresponding read-only struct parameter. -/
def forwarding (prog : Program) (name : Name) (ps : List Param) : List Expr → List Param → Bool
  | [], _ => true
  | a :: rest, params => (!forwarded prog name ps a || params.head?.any (structParam prog)) &&
      forwarding prog name ps rest params.tail

/-- No field is passed directly to a mutable parameter. -/
def mutableArgs (args : List Expr) (ps : List Param) : Bool :=
  (args.zip ps).all fun (a, p) => p.conv != .mutable || !(a matches .place (.field ..))

mutual
/-- Scalar expressions may read fields of the receiver and borrowed parameters
and pass borrows to ordinary functions. -/
def scalar (prog : Program) (name : Name) (ps : List Param) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => ((places prog name ps).lookup x).isNone
  | .place p => readsField prog (places prog name ps) p
  | .unary _ a => scalar prog name ps a
  | .binary _ a b => scalar prog name ps a && scalar prog name ps b
  | .call f args => ((places prog name ps).lookup f).isNone && structFree prog f &&
      (findCallee prog f).any (fun fd => mutableArgs args fd.params &&
        forwarding prog name ps args fd.params) &&
      actuals prog name ps args
  | _ => false

/-- The arguments of a nested call or recursive construction are scalar
expressions or borrowed struct places. -/
def actuals (prog : Program) (name : Name) (ps : List Param) : List Expr → Bool
  | [] => true
  | a :: rest => (scalar prog name ps a || forwarded prog name ps a) &&
      actuals prog name ps rest
end

/-- A literal or a scalar parameter of the destination type. -/
def atom (ps : List Param) (t : Ty) : Expr → Bool
  | .int _ => t == .int
  | .bool _ => t == .bool
  | .place (.var x) => ps.any fun p => p.name == x && p.ty == t && scalarParam p
  | _ => false

/-- The declared type of a nonempty field path of the receiver. -/
def target (prog : Program) (name : Name) : Place → Option Ty
  | p@(.field ..) => if fieldRoot p == some "self" then fieldPathTy prog (.struct name) p else none
  | _ => none

/-- A source other than a scalar expression can construct a struct field
when the receiver is known empty. Only fieldwise construction from atoms
is allowed here, even when other calls can use explicit initializers. -/
def source (prog : Program) (name : Name) (ps : List Param) (fresh : Bool) (t : Ty) (e : Expr) : Bool :=
  atom ps t e ||
    ((t == .int || t == .bool) && ordinaryNames prog ps && scalar prog name ps e) ||
    match e with
    | .place p => (t == .int || t == .bool) && target prog name p == some t
    | .call f args => fresh && t == .struct f && (findStruct prog f).any fun sd =>
        sd.init.isNone && sd.fieldwiseInit && args.length == sd.fields.length &&
          (args.zip (sd.fields.map (·.2))).all fun (a, u) => atom ps u a
    | _ => false

/-- A write to a parameter leaves the receiver alone. A field write, a
join and a loop each end the guarantee of an empty receiver. Statements
after returns must still belong to the same grammar. -/
def body (prog : Program) (name : Name) (ps : List Param) : Bool → List Stmt → Bool
  | _, [] => true
  | fresh, .ret none :: rest => body prog name ps fresh rest
  | fresh, .ret (some (.call f args)) :: rest =>
    f == name && ordinaryNames prog ps && actuals prog name ps args &&
      forwarding prog name ps args ps && mutableArgs args ps &&
      body prog name ps fresh rest
  | fresh, .assign (.var x) e :: rest =>
    ps.any (fun p => p.name == x && p.conv == .mutable && scalarParam p &&
      source prog name ps fresh p.ty e) && body prog name ps fresh rest
  | fresh, .assign p e :: rest =>
    (target prog name p).any (fun t => source prog name ps fresh t e) &&
      body prog name ps false rest
  | fresh, .ifElse c yes no :: rest =>
    source prog name ps fresh .bool c &&
      body prog name ps fresh yes && body prog name ps fresh no &&
      body prog name ps false rest
  | _, .whileLoop c loop :: rest =>
    source prog name ps false .bool c && body prog name ps false loop &&
      body prog name ps false rest
  | _, _ => false

/-- An explicit initializer with the receiver first, then scalar or borrowed
struct parameters. A struct without fields is already whole on entry. -/
def eligible (prog : Program) (sd : StructDecl) (fd : FunDecl) : Bool :=
  fd.name == "__init__" &&
    fd.params.head?.any (fun p => p.conv == .out && p.name == "self" && p.ty == .struct sd.name) &&
    fd.params.tail.all (fun p => scalarParam p || structParam prog p) &&
    body prog sd.name fd.params.tail (!sd.fields.isEmpty) fd.body

theorem borrow_eq (prog : Program) (P : List (Name × Ty)) (e : Expr) :
    borrow prog P e = forwardPlace prog P e := by
  cases e <;> simp only [borrow, forwardPlace, fieldRoot_eq, fieldPathTy_eq] <;> rfl

theorem forwarded_eq (prog : Program) (name : Name) (ps : List Param) (a : Expr) :
    forwarded prog name ps a = initializerBorrow prog name ps a := by
  cases a <;> simp only [forwarded, initializerBorrow, borrow_eq, fieldRoot_eq] <;> rfl

theorem forwarding_eq (prog : Program) (name : Name) (ps : List Param) (args : List Expr)
    (params : List Param) :
    forwarding prog name ps args params = initializerForward prog name ps args params := by
  induction args generalizing params with
  | nil => rfl
  | cons a rest ih =>
    simp only [forwarding, initializerForward, forwarded_eq, ih]
    rfl

mutual
theorem scalar_eq (prog : Program) (name : Name) (ps : List Param) : (e : Expr) →
    scalar prog name ps e = initializerExpr prog name ps e
  | .place (.field ..) => readsField_eq _ _ _
  | .call f args => by
    simp only [scalar, initializerExpr, forwarding_eq, actuals_eq prog name ps args]
    rfl
  | .unary _ a => scalar_eq prog name ps a
  | .binary _ a b => by simp only [scalar, initializerExpr, scalar_eq prog name ps a, scalar_eq prog name ps b]
  | .place (.var _) | .place (.index ..) | .place (.transferred _) | .int _ | .bool _ | .str _
  | .transfer _ | .copy _ | .method .. | .list .. | .listInit .. | .withDrops .. | .temp ..
  | .funRef .. | .callValue .. => rfl

theorem actuals_eq (prog : Program) (name : Name) (ps : List Param) : (args : List Expr) →
    actuals prog name ps args = initializerArgs prog name ps args
  | [] => rfl
  | a :: rest => by
    simp only [actuals, initializerArgs, scalar_eq prog name ps a, forwarded_eq, actuals_eq prog name ps rest]
end

theorem target_eq (prog : Program) (name : Name) (p : Place) :
    target prog name p = initializerField prog name p := by
  cases p <;> simp only [target, initializerField, fieldRoot_eq, fieldPathTy_eq]

theorem source_eq (prog : Program) (name : Name) (ps : List Param) (fresh : Bool) (t : Ty) (e : Expr) :
    source prog name ps fresh t e = initializerSource prog name ps fresh t e := by
  cases e <;> simp only [source, initializerSource, scalar_eq, target_eq] <;> rfl

/-- Each return in the public grammar is bare or constructs a replacement. -/
theorem body_ops (prog : Program) (name : Name) (ps : List Param) (fresh : Bool) (stmts : List Stmt)
    (h : body prog name ps fresh stmts = true) :
    initializerBlock prog name ps fresh stmts = true := by
  have names : ordinaryNames prog ps = initializerParams prog ps := rfl
  have args : mutableArgs = initializerActuals := rfl
  induction fresh, stmts using body.induct <;>
    simp only [body, names, args, source_eq, target_eq, forwarding_eq, actuals_eq, Bool.and_eq_true] at h <;>
    try contradiction
  all_goals simp only [initializerBlock, Bool.and_eq_true]
  all_goals grind

theorem eligible_ops {prog : Program} {sd : StructDecl} {fd : FunDecl}
    (h : eligible prog sd fd = true) : initializerEligible prog sd fd = true := by
  simp only [eligible, initializerEligible, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, body_ops _ _ _ _ _ h.2⟩

end MojoGrimoire.Soundness.StructFunctions.v1
