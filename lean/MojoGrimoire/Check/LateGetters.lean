import MojoGrimoire.Core.Getters
import MojoGrimoire.Check.Members

/-!
The method of a struct that writes the part of a value that another method
reads, and the subscripts and attributes that are read late because there is one
(#2047).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The method that is the other of the pair of the method `f` of a struct, one
that reads a part of a value or one that writes it, as `among` tells
(`setterFor`, `getterFor`): of several, the first that takes the same indices,
or else the first. -/
def pairedMethod (prog : Program) (among : Name → Option Name) (f : Name) : Option Name := do
  let (s, m, other) ← pairedCallee among f
  let sd ← findStruct prog s
  let indices := fun (fd : FunDecl) =>
    (if (getterFor (baseName fd.name)).isSome then fd.params.dropLast else fd.params).tail.map (·.ty)
  let own := (findMethod sd m).map indices
  let others := sd.methods.filter (baseName ·.name == other)
  let fd ← others.find? (fun fd => some (indices fd) == own) <|> others.head?
  return methodCallee s fd.name

/-- Whether a call of `f` is a subscript `p[i]` or an attribute `p.x` that Mojo
reads late: a call of the `__getitem__` of a struct that also declares
`__setitem__`, or of the `__getattr__` of one with `__setattr__` (#2047),
whose subscript is a place of its own, read, as a place operand is, once every
operand of its operation is evaluated, when the getter is called.
With no `__setitem__`, the subscript is a value, and the getter is called
in order, as any other call is (#191), and as a call whose arguments have
turns is (`turnedCallee`). -/
def lateGetter (prog : Program) (f : Name) : Bool := (pairedMethod prog setterFor f).isSome

end MojoGrimoire.Check
