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

/-- The expressions over integer and Boolean literals, simple variables and
calls with no arguments in the scalar fragment. The checker determines
operand types. -/
def scalarExpr : Expr → Bool
  | .int _ | .bool _ | .place (.var _) | .call _ [] => true
  | .unary _ a => scalarExpr a
  | .binary _ a b => scalarExpr a && scalarExpr b
  | _ => false

mutual
/-- The statements in the scalar fragment. Declarations may start empty,
blocks have lexical scope, and loops can take arbitrarily many steps. A
statement may call a function with no arguments, recursively too, and may
return, with or without a value. -/
def scalarStmt : Stmt → Bool
  | .pass => true
  | .expr (.call _ []) => true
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

/-- A parameterless function returning `None`, an `Int` or a `Bool`, with
no origin, built only from the scalar grammar. -/
def scalarFun (fd : FunDecl) : Bool :=
  fd.params.isEmpty && (fd.result == .noneType || fd.result == .int || fd.result == .bool) &&
    fd.origin.isNone && scalarBlock fd.body

/-- A program with no structs whose functions are all scalar functions,
under any names and in any number. Acceptance requires one of them to be
`main`, and a body may call any of them, itself included. -/
def ScalarFunctions (prog : Program) : Prop :=
  prog.structs = [] ∧ ∀ fd ∈ prog.funs, scalarFun fd = true

/-- A scalar function takes no parameters, returns no reference and has a
body in the scalar grammar. -/
theorem scalarFun_parts {fd : FunDecl} (h : scalarFun fd = true) :
    fd.params = [] ∧ fd.origin = none ∧ scalarBlock fd.body = true := by
  simp only [scalarFun, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1, h.1.2, h.2⟩

/-- A single scalar main is one program of scalar functions. -/
theorem ScalarMain.functions {prog : Program} (h : ScalarMain prog) : ScalarFunctions prog := by
  obtain ⟨structs, body, funs, scalar⟩ := h
  refine ⟨structs, fun fd mem => ?_⟩
  rw [funs, List.mem_singleton] at mem
  subst fd
  simp [scalarFun, scalar]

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
