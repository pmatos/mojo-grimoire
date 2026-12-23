import MojoGrimoire.Parse.Functions
import MojoGrimoire.Parse.StructSlices

/-!
The calls that write to a writer (#2056).

A type that conforms to `Writer` has a method `write` for any number of
values that can be written, `w.write(a, b)`, and every such value has
`write_to` and `write_repr_to`, `x.write_to(w)`. A struct's own method of the
name comes first. Whatever the type of the writer, each is the one call that
writes to the place `w` (`MojoGrimoire.Check.writesText`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a value of the type `t` is a writer. -/
def isWriter (prog : Program) (t : Option Ty) : Bool := t.any (conformsTo prog · "Writer")

/-- The call of `callee` that writes the values `args` to the writer `w`. -/
def writesTo (w : Expr) (args : List Expr) (callee := stringWritePart) : Expr × Option Ty :=
  (.call callee ((w :: args).map borrowedTransfer), some .noneType)

/-- The method call `p.m(args)` of a place of type `t`, with its arguments
inferred as `typed`, when it writes to a writer and the type declares no
method of its own for it. -/
def TyEnv.writerCall (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (m : Name)
    (typed : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  guard (["write", "write_string", "write_to", "write_repr_to", writePart, writeAll].contains m)
  let any := t == some (.struct writerName)
  guard (any || (declaredMethod prog t m).isNone)
  let value := stringReceiver p
  match m, typed.get with
  | "write", rs =>
    guard (isWriter prog t)
    return writesTo value (rs.map (·.1)) (if any then stringWriteAll else stringWrite)
  | "$writeAll", rs =>
    guard (isWriter prog t)
    return writesTo value (rs.map (·.1)) stringWriteAll
  | "$write", [r] => return writesTo value [r.1]
  | "write_string", [r] =>
    guard (any || t == some .string)
    guard (textTy r.2 || viewsText r.2)
    return writesTo value [r.1]
  | "write_to", [w] =>
    guard (isWriter prog w.2 && t.any (printable prog))
    return writesTo w.1 [value]
  | "write_repr_to", [w] =>
    guard (isWriter prog w.2)
    let (text, _) ← env.fittingCall prog "repr" (← t) [(value, t)]
    return writesTo w.1 [text]
  | _, _ => none

/-- The method call `p.m(args)` of a place of type `t`, when it is the slice of a
struct (`TyEnv.structSlice`) or writes to a writer (`TyEnv.writerCall`). -/
def TyEnv.earlyCall (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (m : Name)
    (typed : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) :=
  env.structSlice prog p t m typed <|> env.writerCall prog p t m typed

end MojoGrimoire.Parse
