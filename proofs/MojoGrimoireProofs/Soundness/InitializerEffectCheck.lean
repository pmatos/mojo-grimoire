import MojoGrimoireProofs.Soundness.InitializerWrite
import MojoGrimoireProofs.Check.InitializerAssign
import MojoGrimoireProofs.Soundness.ScalarAssignCheck
import MojoGrimoireProofs.Soundness.StructArgCheck
import MojoGrimoireProofs.Soundness.ScalarCheckExpr

/-!
Scalar expressions during construction. A field in an argument,
including an operand of a nested call, needs to be initialized exactly
as a field read directly in an assignment. A mutable argument can name
an ordinary parameter but cannot be a field of the receiver.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check

variable {prog : Program} {name : Name} {ps : List Param} {s : Check.State}
  {v : VarState} {e : Expr}

/-- Scalar expressions built from ordinary variables and scalar fields of
the receiver and borrowed parameters. A call may also forward a borrow. -/
inductive InitializerExpr (prog : Program) (name : Name) (ps : List Param) : Expr → Prop where
  | int (n : Int) : InitializerExpr prog name ps (.int n)
  | bool (b : Bool) : InitializerExpr prog name ps (.bool b)
  | var {x} (other : (initializerPlaces prog name ps).lookup x = none) :
      InitializerExpr prog name ps (.place (.var x))
  | field {p} (read : fieldRead prog (initializerPlaces prog name ps) p = true) :
      InitializerExpr prog name ps (.place p)
  | unary {op a} (arg : InitializerExpr prog name ps a) : InitializerExpr prog name ps (.unary op a)
  | binary {op a b} (left : InitializerExpr prog name ps a) (right : InitializerExpr prog name ps b) :
      InitializerExpr prog name ps (.binary op a b)
  | call {f fd args} (other : (initializerPlaces prog name ps).lookup f = none)
      (free : structFree prog f = true) (found : findCallee prog f = some fd)
      (fields : ∀ a prm, (a, prm) ∈ args.zip fd.params → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g))
      (each : ∀ a ∈ args, initializerBorrow prog name ps a = false → InitializerExpr prog name ps a)
      (forwards : initializerForward prog name ps args fd.params = true) :
      InitializerExpr prog name ps (.call f args)

/-- A forwarded struct is never an ordinary scalar argument. -/
theorem initializerBorrow_false (arg : opArg prog (initializerPlaces prog name ps) e = true) :
    initializerBorrow prog name ps e = false := by
  cases h : initializerBorrow prog name ps e with
  | false => rfl
  | true =>
    simp only [initializerBorrow, Bool.and_eq_true] at h
    obtain ⟨p, x, t, S, rfl, root, named, typed⟩ := forwardPlace_parts h.1
    cases p with
    | var y =>
      cases Option.some.inj root
      simp [opArg, opExpr, named] at arg
    | field q f => simp [opArg, opExpr, fieldRead, root, named, typed] at arg
    | _ => cases root

theorem initializerArg_noIndex
    (expr : initializerBorrow prog name ps e = false → InitializerExpr prog name ps e)
    (p : Place) (i : Expr) : e ≠ .place (.index p i) := by
  intro eq
  subst e
  cases expr rfl with
  | field read => cases read

end MojoGrimoire.Soundness
