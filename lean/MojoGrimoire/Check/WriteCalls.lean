import MojoGrimoire.Check.String
import MojoGrimoire.Check.Printable

/-!
The operations that write to a writer (#1333, #2056).

Inference makes every call that writes, `w.write(a, b)`, `x.write_to(w)` and
those in the library's own text, one of these. They differ in how often a
`String` is given what they write, and in the form that a value is written in.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The callee of `w.write(…)` on a writer `w` whose type the program knows, as
a String (#1333): it appends to the mutable `w` what its arguments write, each
as `print` writes it, with no separator. -/
def stringWrite : Name := stringCallee "write"

/-- The callee of `w.write(…)` on a writer of any type, which gives a String
its arguments twice, even one alone (#2056). -/
def stringWriteAll : Name := stringCallee "writeAll"

/-- The callee that writes one value to a writer, as `x.write_to(w)` does. -/
def stringWritePart : Name := stringCallee "writePart"

/-- The callee that writes a number, a truth value or a text to a writer as
`repr` shows it. -/
def stringWriteRepr : Name := stringCallee "writeRepr"

/-- The callee after which a writer is no `String` for what writes to it, until
`stringWriteClose`: the elements of a list are written so. -/
def stringWriteOpen : Name := stringCallee "writeOpen"

/-- The callee that ends what `stringWriteOpen` began. -/
def stringWriteClose : Name := stringCallee "writeClose"

/-- Whether `f` is the callee of a write to a writer. -/
def writesText (f : Name) : Bool :=
  [stringWrite, stringWriteAll, stringWritePart, stringWriteRepr, stringWriteOpen, stringWriteClose].contains f

/-- The operation of the hidden method `m` of a writer, which only the text of
the library calls, or a body once its `write` is known to be that of a writer
of any type (`writeAll`). -/
def hiddenWrite? (m : Name) : Option Name :=
  [(writePart, stringWritePart), (writeAll, stringWriteAll), ("$repr", stringWriteRepr),
   ("$writeOpen", stringWriteOpen), ("$writeClose", stringWriteClose)].lookup m

/-- The names of the functions that write what `repr` gives for the arguments
of `format`, if `f` is a call of it, whose template may ask for that. -/
def shownBy (f : Name) : List Name :=
  match stringOp f with
  | some (.format ts) => (ts.filter (· matches .struct _ | .list _ | .array ..)).map fun t => functionName reprWriter [Print.tyText t]
  | _ => []

end MojoGrimoire.Check
