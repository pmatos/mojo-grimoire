import MojoGrimoireProofs.Soundness.ReceiverPath
import MojoGrimoireProofs.Soundness.ScalarCallValue

/-!
Construction by an explicit initializer. The receiver is allocated before
evaluating the arguments. It is separate from the caller's cells, the
argument temporaries and the fresh cells bound to parameters. The body
must complete the receiver before the first read, inside the function.
The call then destroys argument temporaries, leaving that receiver for
the second read, which gives the construction its value.

The caller can itself be constructing a receiver. For the initializer
blocks covered by `safeInitializerWrites`, the body obligation includes
the replacement that `initReturns` inserts for a return of a copy or
a recursive construction.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- A block has no return with a value, including in its branches and loops. -/
def noValueReturn : List Stmt → Bool
  | [] => true
  | .ret (some _) :: _ => false
  | .ifElse _ a b :: rest => noValueReturn a && noValueReturn b && noValueReturn rest
  | .whileLoop _ body :: rest => noValueReturn body && noValueReturn rest
  | _ :: rest => noValueReturn rest

/-- Without a value return, tracking aliases of the receiver changes no statement. -/
theorem initBody_of_noValueReturn (aliases : List Name) (body : List Stmt)
    (plain : noValueReturn body = true) : initBody aliases body = body := by
  induction aliases, body using initBody.induct <;>
    simp_all [noValueReturn, initBody]

/-- Initializers with only bare returns run their original bodies. -/
theorem initReturns_of_noValueReturn (fd : FunDecl) (plain : noValueReturn fd.body = true) :
    initReturns fd = fd := by
  simp [initReturns, initBody_of_noValueReturn [] fd.body plain]

/-- A read of the completed receiver at the root of its cell succeeds
without changing the store. -/
theorem readReceiver {prog : Program} {s : Name} {m : Machine} {loc : Nat} {v : Value}
    (slot : m.store[loc]? = some v) (whole : WholeValue prog (.struct s) v) :
    ReadOnly (readRef ⟨loc, []⟩) m v := by
  unfold readRef readValue
  refine (inspectPart (r := ⟨loc, []⟩) slot (w := v) rfl).bind ?_
  simp only [Ref.throughBytes, List.any_nil, Bool.and_false, whole.initialized, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact ReadOnly.pure _ _

end MojoGrimoire.Soundness
