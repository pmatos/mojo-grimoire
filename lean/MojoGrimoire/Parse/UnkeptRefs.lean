import MojoGrimoire.Parse.Dispatch

/-!
A call that is a statement of its own and gives a reference into a value that no variable holds (#1594).

In `f(k[0])` with `f(ref x: Int) -> ref[x] Int` the lane `k[0]` of a number is a value, and so is what
`g()` gives in `f(g().n)` and `g().f()`. The reference is not used, so the value dies after the call, as
in `_ = f(k[0])`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the place `p` lies in a value that no variable holds: the lane of a number, or a part of what a
call gives. -/
def TyEnv.liesInValue (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => env.liesInValue prog p
  | .index p _ => (env.placeTy prog p).any (·.isNum) || env.liesInValue prog p
  | .deref .. => true

/-- Whether the call `e` gives a reference, and takes a place in a value that no variable holds, itself or
in an argument that is such a call. -/
def TyEnv.keepsNoValue (prog : Program) (env : TyEnv) : Expr → Bool
  | .call f args => (findCallee prog f).any (·.origin.isSome) &&
      args.attach.any fun ⟨a, _⟩ =>
        (placeOf a).any (env.liesInValue prog) || env.keepsNoValue prog a
  | .method p m _ => env.liesInValue prog p && (declaredMethod prog (env.placeTy prog p) m).any (·.2.origin.isSome)
  | _ => false
termination_by e => sizeOf e
decreasing_by have := List.sizeOf_lt_of_mem ‹_ ∈ args›; simp_wf; omega

end MojoGrimoire.Parse
