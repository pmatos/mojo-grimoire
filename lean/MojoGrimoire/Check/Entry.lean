import MojoGrimoire.Check.State

/-!
The states in which a body starts: how a function holds each parameter of
its declaration, which parts of it are uninitialized, and the exception that
the compiler makes for a method that declares its `self` `out` outside
`__init__`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- How a function holds a parameter of convention `c`, and which of its
parts are uninitialized on entry: the `self` of `__init__` is wholly
uninitialized, and every other parameter wholly initialized. -/
def paramState (prm : Param) : VarState :=
  match prm.conv with
  | .read => ⟨prm.name, prm.ty, .readOnly, [], [], [[]], [], []⟩
  | .ref => ⟨prm.name, prm.ty, .refParam, [], [], [[]], [], []⟩
  | .mutable => ⟨prm.name, prm.ty, .mutable, [], [], [[]], [], []⟩
  | .owned => ⟨prm.name, prm.ty, .owned, [], [], [[]], [], []⟩
  | .out => ⟨prm.name, prm.ty, .constructing, [[]], [], [], [], []⟩
  | .deinit => ⟨prm.name, prm.ty, .dying, [], [], [[]], [], []⟩

/-- How a method that is not `__init__` and declares its `self` `out` holds
it: the compiler gives that `self` the type `None`, so it has no field, no
initializer and is never built, and reading it is a use of an uninitialized
value. -/
def outSelfState (prm : Param) : VarState :=
  ⟨prm.name, .noneType, .constructing, [], [], [], [], [[]]⟩

/-- The states of the parameters of `fd` on entry to its body: as
`paramState` gives each, but the `self` of a method that is not `__init__`
and declares `out self`, which is `outSelfState`. -/
def bodyStates (fd : FunDecl) : List VarState :=
  fd.params.reverse.map fun prm =>
    if prm.conv == .out && fd.name != "__init__" then outSelfState prm else paramState prm

/-- A declaration whose parameters are not `out` starts its body from the
states that `paramState` gives. -/
theorem bodyStates_of_no_out (fd : FunDecl) (ordinary : ∀ prm ∈ fd.params, prm.conv ≠ .out) :
    bodyStates fd = fd.params.reverse.map paramState := by
  simp only [bodyStates]
  apply List.map_congr_left
  intro prm mem
  have hb : (prm.conv == .out) = false :=
    beq_eq_false_iff_ne.mpr (ordinary prm (List.mem_reverse.mp mem))
  simp [hb]

end MojoGrimoire.Check
