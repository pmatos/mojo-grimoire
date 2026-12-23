import MojoGrimoireProofs.Check.RefWrites
import MojoGrimoireProofs.Check.ArgCases

/-!
What the checker requires of a variable `r` bound with `ref` to a variable
`y` that is passed `mut` to a call. The argument is accepted only when the
reference may be changed through and, where the checker validates
ownership, when `r` is still valid and `y` is initialized
(`checkArg_refMut`). `r` is passed as the location `y`, whole
(`passedPlace_refVar`), so the check of exclusivity compares it with the
other locations of the call as `y`. A location passed `mut` that the check
accepts clashes with no other (`checkExclusive_apart`), so the check
rejects the locations of `two(x, r)`, with `r` bound to `x`
(`checkExclusive_refVar_origin`), as it rejects any two locations that may
both be `x` whole, one of them passed `mut` (`checkExclusive_same`). A call
records a change of each place passed `mut`
(`changedArgs_cons_mutable_place`), and a change of `r` is recorded on `y`
(`changePlace_refVar`).

These are facts about the parts of a call. The proof of references to
`Int` and `Bool` (`RefFunctions`, the feature PR of step 2 of #37)
composes them over the whole call. They admit no new program.
-/

namespace MojoGrimoire.Check.RefFacts

open MojoGrimoire.Core TypeCleanup CallInput RootCleanup

/-- A variable is located at its own shape, whole. -/
theorem placeShape_var (prog : Program) (x : Name) : placeShape prog (.var x) = pure (some (x, [])) := rfl

end MojoGrimoire.Check.RefFacts
