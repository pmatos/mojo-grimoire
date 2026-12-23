import MojoGrimoire.Check.Stmt

/-!
The cases of `print`, one at a time. The statement prepares and checks its
arguments, rechecks their delayed loads, and checks the drops that
elaboration puts around a literal argument once the operation's operands
are read. Used as a value, `print` writes a string literal as it is, and
checks any other value by reference at a type it writes; it checks no
arguments when it has none, and otherwise its first, marks it, and then
the rest.

These lemmas characterize `checkSimple`'s print case, `printArg` and
`printArgs` for proofs elsewhere, which reach them through these cases and
not by unfolding them (ADR-2026-12-04-1042).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- `print` checks any other value but a string by reference. -/
theorem printArg_value (prog : Program) {e : Expr} (notStr : ∀ t, e ≠ .str t)
    (notWrapped : ∀ t es pre early post, e ≠ .withDrops (.list t es) pre early post) :
    printArg prog e = (do
      let t ← checkExprAs prog true e true
      unless printable t do throw (CheckError.notPrintable t)) := by
  cases e with
  | str t => exact absurd rfl (notStr t)
  | withDrops inner pre early post =>
    cases inner with
    | list t es => exact absurd rfl (notWrapped t es pre early post)
    | _ => simp [printArg]
  | int _ | bool _ | place _ | transfer _ | copy _ | call _ _ | method _ _ _
  | unary _ _ | binary _ _ _ | list _ _ | listInit _ _ | temp _ _ => simp [printArg]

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
