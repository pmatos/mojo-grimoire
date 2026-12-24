import MojoGrimoire.Core.Turns

/-!
The names of callees that stand for a method of a struct, and what such a name
says: the struct and the method, whether the call is that of an operator, and
the order in which its operands are evaluated.
-/

namespace MojoGrimoire.Core

/-- The callee of a call of the method `m` of the struct `s` as a
function, written `s.m`, which takes the receiver as its first argument,
as Mojo's `S.m(r, …)` does. Inference makes such a call of an operator
or a call whose operand is a struct that declares the method (#191). With `reflected`, written `~s.m`, its first two
parameters are swapped: a reflected operator, such as `a + b` that
calls `b.__radd__(a)`, evaluates its operands left to right and passes
the right one as the receiver. No name of a program holds `.` or `~`,
so no such callee names a function or a struct. -/
def methodCallee (s m : Name) (reflected : Bool := false) : Name :=
  (if reflected then "~" else "") ++ s ++ "." ++ m

/-- The parts of the name `g` between its dots outside brackets. -/
def dotParts (g : Name) : List String :=
  let step := fun (depth, part, parts) c =>
    if c == '.' && depth == 0 then (0, [], part :: parts)
    else (if c == '[' then depth + 1 else if c == ']' then depth - 1 else depth, c :: part, parts)
  let (_, part, parts) := g.toList.foldl step (0, ([] : List Char), ([] : List (List Char)))
  (part :: parts).reverse.map (String.ofList ·.reverse)

/-- The struct and the method that the callee `f` names, and whether it is
reflected, when it is a `methodCallee`, whatever its arguments' turns
(`turnedCallee`). An instance of a generic method names its struct twice. -/
def calleeMethod (f : Name) : Option (Name × Name × Bool) :=
  let f := calleeName f
  let (reflected, g) := if f.startsWith "~" then (true, (f.drop 1).toString) else (false, f)
  -- The brackets of a type, `SIMD[DType.int8, 4]`, may hold dots.
  match if g.contains '[' then dotParts g else g.splitOn "." with
  | [s, m] => some (s, m, reflected)
  | [s, t, m] => if s == t then some (s, t ++ "." ++ m, reflected) else none
  | _ => none

/-- Whether the callee `f` is the setter that `q[i] = e` calls. A call of it
that a program writes stays a method call, and so does one whose arguments
have turns. A name that does not end so is told apart without splitting it. -/
def setterCallee (f : Name) : Bool :=
  f.endsWith ".__setitem__" && (calleeTurns f).1.isEmpty &&
    (calleeMethod f).any fun (_, m, reflected) => m == "__setitem__" && !reflected

/-- Whether the callee `f` is the reflected method that an operator calls on
its right operand. -/
def reflectedCallee (f : Name) : Bool :=
  (calleeMethod f).any (·.2.2)

/-- The turns of the operands of a call of `f`: those of its arguments
(`calleeTurns`), or of the operands of a reflected operator, whose method
takes the right one first; none when each stands in its parameter's place. -/
def operandTurns (f : Name) : List Nat :=
  if reflectedCallee f then [1, 0] else (calleeTurns f).1

/-- The in-place operator methods, including those whose operator syntax
is outside the subset (#200). -/
def inPlaceOperator (m : Name) : Bool :=
  ["__iadd__", "__isub__", "__imul__", "__itruediv__", "__ifloordiv__", "__imod__",
    "__ipow__", "__imatmul__", "__ilshift__", "__irshift__", "__iand__", "__ixor__",
    "__ior__"].contains m

/-- Whether the callee `f` is the in-place method of a struct that an
operator such as `p += e` calls: its receiver must be a place that may
change, whatever the convention of its `self`. -/
def inPlaceCallee (f : Name) : Bool :=
  (calleeMethod f).any fun (_, m, reflected) =>
    inPlaceOperator m && !reflected

end MojoGrimoire.Core
