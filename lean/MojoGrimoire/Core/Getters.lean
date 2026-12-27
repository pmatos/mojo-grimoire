import MojoGrimoire.Core.Keywords

/-!
The pairs of methods that read and write a part of a value: `__getitem__` with
`__setitem__` for a subscript `a[i]`, and `__getattr__` with `__setattr__` for
an attribute `a.x` that its type does not have (#2047).

An attribute that a method answers is a place like a subscript, whose index is
its name: `a.x` is read with `a.__getattr__("x")` where `a[i]` is with
`a.__getitem__(i)`.
-/

namespace MojoGrimoire.Core

/-- The callee that stands for the name of an attribute as the index of a
place. -/
def attributeCall : Name := "$attribute"

/-- The index of the attribute `x`. -/
def attributeIndex (x : Name) : Expr := .call attributeCall [.str x]

/-- The attribute that the index `i` names, if it does (`attributeIndex`). -/
def attribute? : Expr → Option Name
  | .call f [.str x] => if f == attributeCall then some x else none
  | _ => none

/-- The argument that the index `i` is for its getter: the name of an
attribute, or `i` itself. -/
def indexValue (i : Expr) : Expr := ((attribute? i).map Expr.str).getD i

/-- The callee that stands for several indices of a subscript once they are bound
(`boundIndicesCall`) to the declarations `getter` and `setter`, with the `turns` of
the indices when each does not stand in its parameter's place. -/
def indicesFor (turns : List Nat) (getter setter : Name) : Name :=
  if turns.isEmpty && getter == "__getitem__" && setter == "__setitem__" then boundIndicesCall
  else s!"{boundIndicesCall} {turnedCallee turns getter} {setter}"

/-- The getter and the setter that the several indices `i` are bound to, when
their names are not those of the first declarations (`indicesFor`). -/
def boundPair? : Expr → Option (Name × Name)
  | .call f _ => match f.splitOn " " with
    | ["$bound", getter, setter] => some (calleeName getter, setter)
    | _ => none
  | _ => none

/-- The turns of the several indices for which the callee `f` stands (`indicesFor`). -/
def indexTurns (f : Name) : List Nat :=
  match f.splitOn " " with
  | ["$bound", getter, _] => (calleeTurns getter).1
  | _ => []

/-- The callee `f` that stands for several indices, once each stands in its
parameter's place. -/
def withoutTurns (f : Name) : Name :=
  match f.splitOn " " with
  | ["$bound", getter, setter] => indicesFor [] (calleeName getter) setter
  | _ => f

/-- `other` for as many arguments as `m` takes, when `m` is a copy of `own` for so
many (`packCopy`). -/
def otherCopy (own other m : Name) : Option Name :=
  if !m.startsWith (own ++ "*") then none else
  let n := (m.drop (own.length + 1)).toString
  if n.isNat then some (other ++ "*" ++ n) else none

/-- The arguments that the index `i` is for its getter: the one that it stands
for (`indexValue`), or each of several (`isBoundIndices`, #1599). -/
def indexValues : Expr → List Expr
  | .call f args => if isBoundIndices f then args else [indexValue (.call f args)]
  | i => [i]

/-- The method that reads a place with the index `i`. -/
def getterOf (i : Expr) : Name :=
  if (attribute? i).isSome then "__getattr__" else ((boundPair? i).map (·.1)).getD "__getitem__"

/-- The method of a struct that converts an index once the getter of a subscript read late is
called: a conversion that a getter takes by value is read as late as the subscript (#1582). It
stands for an `@implicit` initializer. -/
def laterName : Name := "__later__"

/-- The method that writes what the method of the name `m` reads, if `m` is one
that reads a part of a value, or `m` itself for a conversion (`laterName`), which nothing writes; for a copy of `__getitem__(*i)` for so many indices
(`packCopy`), that of `__setitem__(*i, v)` for as many. -/
def setterFor (m : Name) : Option Name :=
  match m with
  | "__getitem__" => some "__setitem__"
  | "__getattr__" => some "__setattr__"
  | "__later__" => some "__later__"
  | _ => otherCopy "__getitem__" "__setitem__" m

/-- The method that reads what the method of the name `m` writes
(`setterFor`). -/
def getterFor (m : Name) : Option Name :=
  match m with
  | "__setitem__" => some "__getitem__"
  | "__setattr__" => some "__getattr__"
  | _ => otherCopy "__setitem__" "__getitem__" m

/-- The method that writes a place with the index `i`. -/
def setterOf (i : Expr) : Name :=
  if (attribute? i).isSome then "__setattr__" else ((boundPair? i).map (·.2)).getD "__setitem__"

/-- The struct and the method that the callee `f` names, when the method is one
of the pairs, by the name that it is written with: `among` tells which. A
reflected callee is none, and neither is one whose arguments have turns. Most
callees name no method with underscores, which is told first. -/
def pairedCallee (among : Name → Option Name) (f : Name) : Option (Name × Name × Name) := do
  guard ((f.splitOn ".__").length > 1 && (calleeTurns f).1.isEmpty)
  let (s, m, reflected) ← calleeMethod f
  guard !reflected
  return (s, m, ← among (baseName m))

/-- Whether the callee `f` is the setter that `q[i] = e` or `q.x = e` calls. A
call of it that a program writes stays a method call, and so does one whose
arguments have turns. -/
def setterCallee (f : Name) : Bool := (pairedCallee getterFor f).isSome

end MojoGrimoire.Core
