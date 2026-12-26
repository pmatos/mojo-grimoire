import MojoGrimoire.Parse.NamedMembers

/-!
Brackets after a method that has no parameters in brackets, as in `s.upper[0]()` (#2079).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The call `c(args)` when `c` gives a method that has no parameters in brackets some of them, as
in `s.upper[0]()`: no declaration takes them. Of a field, empty brackets ask for an element with no
index. -/
def bracketedMethod? (prog : Program) (env : TyEnv) (c : Expr) (args : List Expr) : Option Expr := do
  let .place q := c | none
  let (p, m, several) ← match q with
    | .index (.field p m) _ => some (p, m, false)
    | .field p m => some (p, genericHead m, true)
    | _ => none
  guard (!several || q != .field p m)
  let t ← (inferBase prog env p).ty
  -- Those of the library's own structs may have parameters, as `a.load[ordering=o]()` has.
  guard (!several || !(match t with | .struct s => isLibraryName s | _ => false))
  match boundMethod? prog t m with
  | some (.ambiguousCall _) => return .method p (noMatchName m) args
  | some _ => return .call (misboundCallee .extra) args
  | none => pure ()
  guard (q == .field p (m ++ "[]") && (fieldOf prog t m).isOk)
  pure (.callValue .unknown (.method (.field p m) "__getitem__" []) args)

end MojoGrimoire.Parse
