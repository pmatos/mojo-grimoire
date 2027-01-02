import MojoGrimoire.Check.LiteralFit
import MojoGrimoire.Check.Pass

/-!
What the compiler types of a call before it reads the call's first argument, a
place (`typeFirst`). The call is then checked, its arguments included, and
what was typed ahead is not typed again, however deep a subscript stands in
the index of another (`State.ahead`, #2474).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What the compiler types of a call of `f` before it reads its first
argument, the place `p`: `recv` types that place, and `rest` the other
arguments. The receiver of an in-place method that inference made is
typed first, its indices included. A subscript `p[i]` of a struct, which
inference makes the call `S.__getitem__(p, i)`, has its index typed
against the getter's parameter first, as any subscript's is
(`checkIndex`), so that an unknown name or a type that does not fit in it
is reported before a use of `p` moved or uninitialized (#191), and so is
an implicit copy in the index, or of a place it passes to a `var`
parameter, which the compiler reports after the types. While copies are
not checked (`copyChecks`), neither that copy nor a conversion
that only a function name permits counts (`expectArg`), and a function's name converts as `nameConverts`
says (#1398). Errors of a later pass do not count there, nor an index with no type here, such as a
literal of `Int`s of the wrong length or of elements that do not fit, which
the call reports later, nor a misfit when the getter takes another number of
arguments, which the call reports (#1537). The state is left as it was.

Gives how to run the check of the call then. What was typed here is checked
as typed `ahead`, once `recv` types too. In the type phase the check types
the index itself, so the index is typed first only where the receiver has an error,
which would come before the index's. -/
def typeFirst {α : Type} (prog : Program) (f : Name) (p : Place) (recv : CheckM Unit)
    (rest : List (Expr × CheckM Ty)) : CheckM (CheckM α → CheckM α) := do
  let s ← get
  if s.ahead then return id
  if inPlaceCall f then
    inTypePhase recv
    set s
    return id
  let (some _, .ok sig) := (pairedCallee setterFor f, callSig prog f) | return id
  let typing : CheckM Bool := tryCatch (inTypePhase do
      for (prm, a, t) in sig.params.drop 1 |>.zip rest do
        let ty ← tryCatch t fun err => do
          unless a matches .list .. && err matches .noMatchingInit _ do throw err
          pure .unknown
        unless ty == .unknown || sig.params.length != rest.length + 1 || viewsList ty prm.ty || a matches .funRef _ && nameConverts ty prm.ty do
          -- What the origins in the two types are is known only once the call is (#1820).
          unless alikeButOrigins ty prm.ty do expectArg (calleeFit f) prm.ty ty
          if (← get).copyChecks && prm.conv == .owned && a matches .place _ &&
              copyingOf prog ty != .implicit then
            throw (CheckError.implicitCopy ty)
      pure true) fun err => do
    unless err matches .noMatchingInit .int do throw err
    pure false
  let passes (x : CheckM Unit) : CheckM Bool := tryCatch (do x; pure true) fun _ => pure false
  if s.phase == .type then
    return fun check => tryCatch check fun err => do
      let received ← passes do
        recv
        if let prm :: _ := sig.params then discard (passPlaceArg prog (calleeFit f) f prm p)
      set s
      unless received do discard typing
      throw err
  let typed ← typing
  set s
  let typed ← if typed then passes (inTypePhase recv) else pure false
  set s
  pure (if typed then typedAhead false else id)

end MojoGrimoire.Check
