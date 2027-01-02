import MojoGrimoire.Comptime.Opened
import MojoGrimoire.Comptime.Scope
import MojoGrimoire.Core.Closure
import MojoGrimoire.Comptime.OpenForms

/-!
The heads of functions inside functions whose arguments have open types: what these leave open are
parameters in brackets, as in any other function (`MojoGrimoire.Comptime.openedParams`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The struct around the scope `sc`, as the source names it. -/
def ownerOf (sc : Scope) : M (Option Name) := do
  match sc.names.lookup "Self" with
  | some (.type (.struct x)) => pure (((← get).structs.lookup x).map (·.1))
  | _ => pure none

/-- The type that `m`, a constant that is not computed yet, is written as. -/
def Meaning.written? : Meaning → Option Expr
  | .later _ _ e .. => (writtenType? e).map fun _ => e
  | _ => none

/-- The program as written with the types that the constants of the blocks around
`sc` are written as, which come before those of the file. -/
def sourceWithLocals (sc : Scope) : M Program := do
  let p := (← get).source
  let locals := sc.names.filterMap fun (x, m) => m.written?.map fun e =>
    { owner := none, name := x, sig := {}, ty := .unknown, value := some e, before := 0 }
  pure { p with constants := locals ++ p.constants }

/-- The head `h` of a function inside the one around `sc`, where the types of the
arguments leave parameters open: these are parameters in brackets too then. -/
def openedHead (sc : Scope) (h : NestedHead) : M NestedHead := do
  let (p, owner) := (← sourceWithLocals sc, ← ownerOf sc)
  let fd : FunDecl := ⟨h.name, openFormParams p owner h.params, h.result, [], h.origin, h.raises⟩
  let (fd, sig) := openedParams p owner fd (openFormSig p owner { params := h.brackets, claims := h.claims })
  pure { h with params := fd.params, brackets := sig.params }

end MojoGrimoire.Comptime
