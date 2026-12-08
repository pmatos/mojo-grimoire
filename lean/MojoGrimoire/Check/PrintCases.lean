import MojoGrimoire.Check.Stmt

/-!
What validation does with the print statement, case by case: the
statement prepares and checks its arguments, rechecks their delayed loads,
and checks the drops that elaboration puts around a literal argument.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The print case of `checkSimple`: it prepares and checks the arguments,
rechecks their delayed loads, and checks the drops that elaboration puts
around a literal argument once the operation's operands are read. -/
theorem checkSimple_print (prog : Program) (sig : FunDecl) (args : List Expr) :
    checkSimple prog sig (.print args) = (do
      rejectCalledVar prog "print" (typeArgs prog args)
      let ks ← typedFirst (args.forM (argOwn prog))
        (args.attach.mapM fun ⟨e, _⟩ => do checkPrintArg prog e; mark)
      recheckPlaces prog args ks
      recheckLiterals prog args ks
      let _ ← finishGetterLoads prog args .getters .noneType
      args.forM (checkPrintLiteralDrops prog)) := by
  rw [checkSimple.eq_def]

/-- The drops that elaboration puts around a literal argument of `print`. -/
theorem checkPrintLiteralDrops_wrapped (prog : Program) (t : Ty) (es : List Expr)
    (pre early post : List Place) :
    checkPrintLiteralDrops prog (.withDrops (.list t es) pre early post) = (do
      checkPreCall prog (.list t es) pre
      let _ ← endDrops prog (early ++ post) .noneType) := by
  rw [checkPrintLiteralDrops.eq_def]

/-- `print` checks no drops around an argument that is not a wrapped
literal. -/
theorem checkPrintLiteralDrops_other (prog : Program) {e : Expr}
    (notWrapped : ∀ t es pre early post, e ≠ .withDrops (.list t es) pre early post) :
    checkPrintLiteralDrops prog e = pure () := by
  cases e with
  | withDrops inner pre early post =>
    cases inner with
    | list t es => exact absurd rfl (notWrapped t es pre early post)
    | int _ | bool _ | str _ | place _ | transfer _ | copy _ | call _ _ | method _ _ _
    | unary _ _ | binary _ _ _ | listInit _ _ | temp _ _ | withDrops _ _ _ _ =>
      simp [checkPrintLiteralDrops.eq_def]
  | int _ | bool _ | str _ | place _ | transfer _ | copy _ | call _ _ | method _ _ _
  | unary _ _ | binary _ _ _ | list _ _ | listInit _ _ | temp _ _ =>
    simp [checkPrintLiteralDrops.eq_def]


end MojoGrimoire.Check
