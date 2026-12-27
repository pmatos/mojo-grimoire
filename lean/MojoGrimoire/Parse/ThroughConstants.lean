import MojoGrimoire.Parse.Range

/-!
What a type alone gives, named through a value that is no variable (#1599):
`Int.MAX.MIN`, `xs[1].INLINE_CAPACITY` or `make().MAX`. A subscript or a call on the
way still runs. Variables and their fields are the case of `TyEnv.typeConstant`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the inferred place `p` runs nothing: no subscript and no call stands in it, or it is itself what a
type alone gives. -/
def runsNothing : Place → Bool
  | .deref x (.unary (.cast _) (.num _)) | .deref x (.num _) | .deref x (.bool _) | .deref x (.str _) => x == typeMemberMark
  | p => !foundOnce p

/-- What the type `t` of the value at `p` alone gives as its member `m`, a constant or a type,
once the value is found. A variable, or the name of a type, is not such a value. -/
def constantThrough? (prog : Program) (p : Place) (t : Option Ty) (m : Name) : Option InferredPlace := do
  guard !(p matches .var _)
  let t ← t
  let (e, u) ← typeConstant? prog t m <|> t.vector?.bind (laneBound? · m)
  some ⟨.deref typeMemberMark (if runsNothing p then e else .call throughValueCall [.place p, e]), u, false⟩

end MojoGrimoire.Parse
