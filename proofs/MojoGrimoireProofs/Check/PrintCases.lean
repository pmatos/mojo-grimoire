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

/-- A string literal in a print statement needs no type check. -/
theorem checkPrintArg_str (prog : Program) (text : String) :
    checkPrintArg prog (.str text) = pure () := by
  rw [checkPrintArg]

/-- A string literal has no place to read once the other arguments have run. -/
theorem lateLocs_str (prog : Program) (text : String) :
    lateLocs prog (.str text) = pure [] := by
  simp only [lateLocs, locsOf]
  rfl

/-- A string literal has no element locations to recheck. -/
theorem literalLocs_str (prog : Program) (text : String) :
    literalLocs prog (.str text) = pure [] := by
  simp [literalLocs]

/-- A string literal has no getter to clean up. -/
theorem getterHasCleanup_str (prog : Program) (text : String) :
    getterHasCleanup prog (.str text) = false := by
  simp [getterHasCleanup]

/-- `print` writes a string literal as it is. -/
theorem printArg_str (prog : Program) (t : String) : printArg prog (.str t) = pure () := by
  simp [printArg]

/-- `print` checks a literal argument through the drops elaboration puts
around it, which are checked once the operation's operands are read. -/
theorem printArg_wrapped (prog : Program) (t : Ty) (es : List Expr)
    (pre early post : List Place) :
    printArg prog (.withDrops (.list t es) pre early post) = printArg prog (.list t es) := by
  simp [printArg]

/-- `print` checks any other value but a string and a function by reference. -/
theorem printArg_value (prog : Program) {e : Expr} (notStr : ∀ t, e ≠ .str t)
    (notFun : ∀ f, e ≠ .funRef f) (notWrapped : ∀ t es pre early post, e ≠ .withDrops (.list t es) pre early post) :
    printArg prog e = writableArg prog false e (checkExprAs prog true e true) := by
  rw [printArg]
  · exact notStr
  · exact notFun
  · exact notWrapped

/-- `print` checks no arguments when it is given none. -/
theorem printArgs_nil (prog : Program) : printArgs prog [] = pure [] := by
  rw [printArgs.eq_1]

/-- `print` checks its first argument, marks it, and then the rest, when that
argument is no layout, which would say which of the rest are a `sep` or an `end`. -/
theorem printArgs_cons (prog : Program) {e : Expr} (notFun : ∀ f, e ≠ .funRef f) (es : List Expr) :
    printArgs prog (e :: es) = (do
      printArg prog e
      pure ((← mark) :: (← printArgs prog es))) := by
  have after : placesAfter [] e = [] := by
    unfold placesAfter
    split
    · exact absurd rfl (notFun _)
    · rfl
  rw [printArgs.eq_2, after]
  rfl

/-- The print case of `checkSimple`: it types and checks the arguments,
then what the views among them show, and finishes the text. The value of a
call must be one that may end there. -/
theorem checkSimple_print (prog : Program) (sig : FunDecl) (args : List Expr) :
    checkSimple prog sig (.print args) = (do
      rejectCalledVar prog "print" (typeArgs prog args)
      rejectRaisingHole prog args
      operation (deferMatch? (some fun _ => pure ())
          ((args.forM fun e => unless unsettled e do argOwn prog e) *> checkPointerAccess prog args)
        (args.attach.zipIdx.mapM fun (⟨e, _⟩, i) => do
          if isBetween args i then checkBetween prog e else checkPrintArg prog e (isHole args i)
          mark))
        (finishText prog false args)
      recordPrint) := by
  rw [checkSimple.eq_def]

/-- Running a step for each value of a list with its position is running it
for each value when the step does not use the position. -/
theorem mapM_zipIdx {α β : Type} {f : α × Nat → CheckM β} {g : α → CheckM β} (same : ∀ a i, f (a, i) = g a) :
    ∀ (xs : List α) (k : Nat), (xs.zipIdx k).mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, k => by
    rw [List.zipIdx_cons, List.mapM_cons, List.mapM_cons, same, mapM_zipIdx same xs (k + 1)]

/-- Without a layout among them, no argument of `print` is a subscript in the hole of a
t-string that raises. -/
theorem rejectRaisingHole_plain (prog : Program) {args : List Expr} (plain : (splitLayout args).1 = none) :
    rejectRaisingHole prog args = pure () := by
  have none (i : Nat) : isHole args i = false := by simp [isHole, plain]
  have never : args.zipIdx.findIdx? (fun _ => false) = .none := List.findIdx?_eq_none_iff.mpr fun _ _ => rfl
  funext s
  cases raises : s.raises <;>
    simp [rejectRaisingHole, none, never, raises, bind, StateT.bind, Except.bind, Pure.pure, StateT.pure, Except.pure,
      MonadState.get, getThe, MonadStateOf.get, StateT.get]

/-- Without a layout among them, no argument of `print` stands in the hole of a
t-string. -/
theorem checkSimple_print_plain (prog : Program) (sig : FunDecl) {args : List Expr}
    (plain : (splitLayout args).1 = none) :
    checkSimple prog sig (.print args) = (do
      rejectCalledVar prog "print" (typeArgs prog args)
      operation (deferMatch? (some fun _ => pure ())
          ((args.forM fun e => unless unsettled e do argOwn prog e) *> checkPointerAccess prog args)
        (args.attach.mapM fun ⟨e, _⟩ => do checkPrintArg prog e; mark))
        (finishText prog false args)
      recordPrint) := by
  have none (i : Nat) : isHole args i = false := by simp [isHole, plain]
  have within (i : Nat) : isBetween args i = false := by simp [isBetween, plain]
  rw [checkSimple_print, rejectRaisingHole_plain prog plain, mapM_zipIdx (g := fun ⟨e, _⟩ => do checkPrintArg prog e; mark)
    (fun a i => by simp only [none, within, Bool.false_eq_true, ite_false])]
  simp only [pure_bind]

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
    | _ => simp [checkPrintLiteralDrops.eq_def]
  | _ => simp [checkPrintLiteralDrops.eq_def]

end MojoGrimoire.Check
