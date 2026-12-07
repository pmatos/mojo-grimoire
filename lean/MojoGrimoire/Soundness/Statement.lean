import MojoGrimoire.Interp.Run

/-!
The statement of checker soundness. A fragment specifies the source syntax
covered by a proof. Acceptance is the result of the executable checker,
and evaluation starts from the output of the executable elaborator.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Interp

/-- A permitted outcome of running an accepted program. The program can
finish or encounter a resource or bounds error. -/
def Allowed : Outcome → Prop
  | .finished _ | .failed .outOfFuel _ | .failed .indexOutOfBounds _ => True
  | .rejected _ | .failed (.stuck _) _ => False

/-- Soundness on a fragment. Each accepted program in it has a permitted
outcome for every amount of fuel at the driver's default depth. -/
def SoundOn (fragment : Program → Prop) : Prop :=
  ∀ prog, fragment prog → checkProgram prog = .ok () →
    ∀ fuel, Allowed (runMain (elabProgram prog) fuel)

/-- The checked driver and direct execution of elaborated code give the
same result on every accepted program, at any depth. -/
theorem run_of_accepted (prog : Program) (h : checkProgram prog = .ok ()) (fuel depth : Nat) :
    run prog fuel depth = runMain (elabProgram prog) fuel depth := by
  simp [run, checkedElaboration_eq, h, Except.map]

/-- Every proof for the elaborated program also applies through the
checked entry point used by the conformance runner. -/
theorem SoundOn.run {fragment : Program → Prop} (h : SoundOn fragment)
    {prog : Program} (mem : fragment prog) (check : checkProgram prog = .ok ()) (fuel : Nat) :
    Allowed (Interp.run prog fuel) := by
  rw [run_of_accepted prog check]
  exact h prog mem check fuel

mutual
/-- The expressions over integer and Boolean literals, simple variables and
calls whose arguments are themselves such expressions, in the scalar
fragment. A call may run a function of the program, whatever its name,
or the standard library's `len`. The checker determines operand types. -/
def scalarExpr : Expr → Bool
  | .int _ | .bool _ | .place (.var _) => true
  | .call _ args => scalarArgs args
  | .unary _ a => scalarExpr a
  | .binary _ a b => scalarExpr a && scalarExpr b
  | _ => false

/-- A list of expressions of the scalar fragment: the arguments of a call. -/
def scalarArgs : List Expr → Bool
  | [] => true
  | a :: rest => scalarExpr a && scalarArgs rest
end

/-- The arguments of a call are in the scalar fragment when each one is. -/
theorem scalarArgs_eq_all (args : List Expr) : scalarArgs args = args.all scalarExpr := by
  induction args with
  | nil => rfl
  | cons a rest ih => simp [scalarArgs, ih]

/-- Each argument of a scalar call is a scalar expression. -/
theorem scalarArgs_mem {args : List Expr} (h : scalarArgs args = true) {a : Expr} (mem : a ∈ args) :
    scalarExpr a = true := by
  rw [scalarArgs_eq_all, List.all_eq_true] at h
  exact h a mem

/-- The arguments of a scalar call are scalar expressions. -/
theorem scalarCall_args {f : Name} {args : List Expr} (h : scalarExpr (.call f args) = true) :
    scalarArgs args = true := by
  simpa only [scalarExpr] using h

/-- A place of the scalar grammar is a variable. -/
theorem scalarPlace_var {p : Place} (h : scalarExpr (.place p) = true) : ∃ x, p = .var x := by
  cases p <;> first | exact ⟨_, rfl⟩ | simp [scalarExpr] at h

/-- Induction over expressions, by the cases of the scalar grammar: the
literals, variables, calls, whose arguments come first, and operators,
and every other expression, which is not in the grammar. -/
theorem scalarExpr_induct (motive : Expr → Prop) (case1 : ∀ n, motive (.int n))
    (case2 : ∀ b, motive (.bool b)) (case3 : ∀ x, motive (.place (.var x)))
    (case4 : ∀ f args, (∀ a ∈ args, motive a) → motive (.call f args))
    (case5 : ∀ op a, motive a → motive (.unary op a))
    (case6 : ∀ op a b, motive a → motive b → motive (.binary op a b))
    (case7 : ∀ e, scalarExpr e = false → motive e) : ∀ e, motive e
  | .int n => case1 n
  | .bool b => case2 b
  | .place (.var x) => case3 x
  | .call f args => case4 f args fun a _ =>
    scalarExpr_induct motive case1 case2 case3 case4 case5 case6 case7 a
  | .unary op a => case5 op a (scalarExpr_induct motive case1 case2 case3 case4 case5 case6 case7 a)
  | .binary op a b => case6 op a b (scalarExpr_induct motive case1 case2 case3 case4 case5 case6 case7 a)
    (scalarExpr_induct motive case1 case2 case3 case4 case5 case6 case7 b)
  | .place (.field q f) => case7 (.place (.field q f)) rfl
  | .place (.index q i) => case7 (.place (.index q i)) rfl
  | .place (.transferred q) => case7 (.place (.transferred q)) rfl
  | .str v => case7 (.str v) rfl
  | .transfer p => case7 (.transfer p) rfl
  | .copy p => case7 (.copy p) rfl
  | .method p m args => case7 (.method p m args) rfl
  | .list t es => case7 (.list t es) rfl
  | .listInit u es => case7 (.listInit u es) rfl
  | .withDrops e pre early post => case7 (.withDrops e pre early post) rfl
  | .temp x e => case7 (.temp x e) rfl
termination_by e => sizeOf e
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; simp_wf; omega)
    | (simp_wf; omega)

mutual
/-- The statements in the scalar fragment. Declarations may start empty,
blocks have lexical scope, and loops can take arbitrarily many steps. A
statement may call a function, recursively too, with scalar arguments,
and may return, with or without a value. -/
def scalarStmt : Stmt → Bool
  | .pass => true
  | .expr (.call f args) => scalarExpr (.call f args)
  | .ret none => true
  | .ret (some e) => scalarExpr e
  | .decl _ t init => (t == .int || t == .bool) && init.all scalarExpr
  | .assign (.var _) e => scalarExpr e
  | .print args => args.all scalarExpr
  | .ifElse c yes no => scalarExpr c && scalarBlock yes && scalarBlock no
  | .whileLoop c body => scalarExpr c && scalarBlock body
  | _ => false

/-- A block of statements in the scalar fragment. -/
def scalarBlock : List Stmt → Bool
  | [] => true
  | s :: rest => scalarStmt s && scalarBlock rest
end

/-- A single parameterless `main` returning `None`, built only from the
scalar grammar. The syntax predicate makes no claim about acceptance. -/
def ScalarMain (prog : Program) : Prop :=
  prog.structs = [] ∧ ∃ body, prog.funs = [⟨"main", [], .noneType, body, none⟩] ∧
    scalarBlock body = true

/-- A parameter of the scalar fragment: an `Int` or a `Bool`, passed
`read`, `var` or `mut`. -/
def scalarParam (prm : Param) : Bool :=
  (prm.conv == .read || prm.conv == .owned || prm.conv == .mutable) && (prm.ty == .int || prm.ty == .bool)

/-- A function with scalar parameters, returning `None`, an `Int` or a
`Bool`, with no origin, built only from the scalar grammar. -/
def scalarFun (fd : FunDecl) : Bool :=
  fd.params.all scalarParam && (fd.result == .noneType || fd.result == .int || fd.result == .bool) &&
    fd.origin.isNone && scalarBlock fd.body

/-- Whether a call of `f` runs no code of a struct of the program: no
struct has the name `f`, and no struct has the name `S` when `f` is the
callee `S.m` of a method (`calleeMethod`). -/
def structFree (prog : Program) (f : Name) : Bool :=
  (findStruct prog f).isNone && (calleeMethod f).all fun (s, _, _) => (findStruct prog s).isNone

mutual
/-- Whether every call that the scalar grammar admits in the expression
`e`, among its operands and arguments, runs no code of a struct of the
program (`structFree`). It says nothing of the forms outside that
grammar, such as a method call or a list, which hold `true`. -/
def callsFree (prog : Program) : Expr → Bool
  | .call f args => structFree prog f && callsFreeArgs prog args
  | .unary _ a => callsFree prog a
  | .binary _ a b => callsFree prog a && callsFree prog b
  | _ => true

/-- Whether every call in the expressions `es` runs no code of a struct. -/
def callsFreeArgs (prog : Program) : List Expr → Bool
  | [] => true
  | a :: rest => callsFree prog a && callsFreeArgs prog rest
end

mutual
/-- Whether every call in the expressions of the statement `s` runs no
code of a struct of the program, for the statements of the scalar
grammar (`callsFree`); the others hold `true`. -/
def stmtFree (prog : Program) : Stmt → Bool
  | .expr e | .ret (some e) | .assign _ e => callsFree prog e
  | .decl _ _ init => init.all (callsFree prog)
  | .print args => args.all (callsFree prog)
  | .ifElse c yes no => callsFree prog c && blockFree prog yes && blockFree prog no
  | .whileLoop c body => callsFree prog c && blockFree prog body
  | _ => true

/-- Whether every call in the block `b` runs no code of a struct. -/
def blockFree (prog : Program) : List Stmt → Bool
  | [] => true
  | s :: rest => stmtFree prog s && blockFree prog rest
end

/-- A program of scalar functions, under any names and in any number,
beside structs that declare no destructor and that elaboration leaves as
they are. Acceptance requires one of the functions to be `main`, and a body
may call any of them, itself included. No call in a function body runs
code of a struct (`blockFree`), so no struct value is ever made. -/
def ScalarFunctions (prog : Program) : Prop :=
  (∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ elabStruct prog sd = sd) ∧
    ∀ fd ∈ prog.funs, scalarFun fd = true ∧ blockFree prog fd.body = true

/-- A scalar parameter is passed `read`, `var` or `mut`, and has the type
`Int` or `Bool`. -/
theorem scalarParam_parts {prm : Param} (h : scalarParam prm = true) :
    (prm.conv = .read ∨ prm.conv = .owned ∨ prm.conv = .mutable) ∧ (prm.ty = .int ∨ prm.ty = .bool) := by
  simpa [scalarParam, or_assoc] using h

/-- A scalar function takes scalar parameters, returns no reference and
has a body in the scalar grammar. -/
theorem scalarFun_parts {fd : FunDecl} (h : scalarFun fd = true) :
    (∀ prm ∈ fd.params, scalarParam prm = true) ∧ fd.origin = none ∧ scalarBlock fd.body = true := by
  simp only [scalarFun, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1, h.1.2, h.2⟩

/-- With no structs, every call runs no code of a struct. -/
theorem structFree_nil {prog : Program} (noStructs : prog.structs = []) (f : Name) :
    structFree prog f = true := by
  simp [structFree, findStruct, noStructs]

mutual
/-- With no structs, every call of an expression runs no code of a struct. -/
theorem callsFree_nil {prog : Program} (noStructs : prog.structs = []) : (e : Expr) →
    callsFree prog e = true
  | .call f args => by simp [callsFree, structFree_nil noStructs, callsFreeArgs_nil noStructs args]
  | .unary _ a => by simp [callsFree, callsFree_nil noStructs a]
  | .binary _ a b => by simp [callsFree, callsFree_nil noStructs a, callsFree_nil noStructs b]
  | .int _ | .bool _ | .str _ | .place _ | .transfer _ | .copy _ | .method .. | .list .. | .listInit ..
  | .withDrops .. | .temp .. => by simp [callsFree]

/-- With no structs, every call of the expressions `es` runs no code of a struct. -/
theorem callsFreeArgs_nil {prog : Program} (noStructs : prog.structs = []) : (es : List Expr) →
    callsFreeArgs prog es = true
  | [] => rfl
  | a :: rest => by simp [callsFreeArgs, callsFree_nil noStructs a, callsFreeArgs_nil noStructs rest]
end

mutual
/-- With no structs, every call of a statement runs no code of a struct. -/
theorem stmtFree_nil {prog : Program} (noStructs : prog.structs = []) : (s : Stmt) →
    stmtFree prog s = true
  | .expr e | .ret (some e) | .assign _ e => by simp [stmtFree, callsFree_nil noStructs e]
  | .decl _ _ init => by cases init <;> simp [stmtFree, callsFree_nil noStructs]
  | .print args => by simp [stmtFree, callsFree_nil noStructs]
  | .ifElse c yes no => by
    simp [stmtFree, callsFree_nil noStructs c, blockFree_nil noStructs yes, blockFree_nil noStructs no]
  | .whileLoop c body => by simp [stmtFree, callsFree_nil noStructs c, blockFree_nil noStructs body]
  | .pass | .ret none | .refDecl .. | .discard _ | .drop _ | .dropIfPresent _ => by simp [stmtFree]

/-- With no structs, every call of a block runs no code of a struct. -/
theorem blockFree_nil {prog : Program} (noStructs : prog.structs = []) : (b : List Stmt) →
    blockFree prog b = true
  | [] => rfl
  | s :: rest => by simp [blockFree, stmtFree_nil noStructs s, blockFree_nil noStructs rest]
end

/-- A single scalar main is one program of scalar functions. -/
theorem ScalarMain.functions {prog : Program} (h : ScalarMain prog) : ScalarFunctions prog := by
  obtain ⟨structs, body, funs, scalar⟩ := h
  refine ⟨fun sd mem => by simp [structs] at mem, fun fd mem => ?_⟩
  rw [funs, List.mem_singleton] at mem
  subst fd
  exact ⟨by simp [scalarFun, scalar], blockFree_nil structs _⟩

/-- The empty main satisfies the soundness statement at every fuel.
This base case runs the actual elaborated function, including cleanup. -/
theorem soundEmptyMain : SoundOn (fun p =>
    ∃ order, p = ⟨[], [⟨"main", [], .noneType, [], none⟩], order⟩) := by
  intro prog mem _ fuel
  obtain ⟨order, h⟩ := mem
  subst prog
  cases fuel with
  | zero => trivial
  | succ fuel =>
    cases fuel with
    | zero => trivial
    | succ fuel =>
      cases fuel <;> trivial

end MojoGrimoire.Soundness
