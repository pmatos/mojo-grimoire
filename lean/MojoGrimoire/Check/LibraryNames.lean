import MojoGrimoire.Check.Binding
import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Check.String

/-!
The names of the parameters of the standard library's functions and methods
(#1740), by which a call may give them an argument.

Each name was found by calling the function without the argument, which the
compiler then names, and by passing it by keyword. Several forms of one
name, each with parameters of its own, are its overloads.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The parameters of the names `xs`, each of which an argument must fill. -/
def required (xs : List Name) : List Formal := xs.map fun x => ⟨x, .regular, none⟩

/-- The parameters of the names `xs`, which take no argument by name. -/
def unnamed (xs : List Name) : List Formal := xs.map fun x => ⟨x, .positional, none⟩

/-- A parameter of the name `x` that a call may leave out. The library
supplies its value, so the expression here stands for none. -/
def optional (x : Name) : Formal := ⟨x, .regular, some (.bool false)⟩

/-- The name of the parameter of a form of `resize` that leaves new elements
with no value, which the model does not cover. -/
def uninitLength : Name := "unsafe_uninit_length"

/-- The overloads of the standard library's function `f`, each by its
parameters; none when the model does not name them. -/
def libraryFunction : Name → List (List Formal)
  | "chr" => [required ["c"]]
  | "ord" => [required ["s"], required ["s"]]
  | "ascii" => [required ["value"]]
  | "atol" => [required ["str_slice"] ++ [optional "base"]]
  | "atof" => [required ["str_slice"]]
  | "len" | "Int" | "Bool" | "Error" => [required ["value"], []]
  | "range" => [required ["end"], required ["start", "end"], required ["start", "end", "step"]]
  | "min" | "max" => [unnamed ["x", "y"], unnamed ["x", "y", "z"]]
  | _ => []

/-- The overloads of the method `m` of a list, each by its parameters. -/
def listParameters : Name → List (List Formal)
  | "append" => [unnamed ["value"]]
  | "insert" => [unnamed ["i", "value"]]
  | "__contains__" => [unnamed ["value"]]
  | "__eq__" | "__ne__" | "__iadd__" => [unnamed ["other"]]
  | "count" => [required ["value"]]
  | "index" => [required ["value"] ++ [optional "start", optional "stop"]]
  | "pop" => [[], required ["i"]]
  | "extend" => [required ["other"], required ["elements"], required ["value"]]
  | "reserve" => [required ["capacity"]]
  | "shrink" => [required ["new_length"]]
  | "resize" => [required ["length", "fill"], required [uninitLength]]
  | "unsafe_get" => [required ["idx"]]
  | "__getitem__" => [required ["idx"], unnamed ["slice"]]
  | _ => []

/-- The overloads of the method `m` of an array, each by its parameters. -/
def arrayParameters : Name → List (List Formal)
  | "__contains__" => [required ["value"]]
  | "__eq__" => [required ["other"]]
  | "unsafe_get" => [required ["idx"]]
  | "__getitem__" => [required ["idx"], unnamed ["slice"]]
  | _ => []

/-- The overloads of the method `m` of a view, each by its parameters. Those
that take a view or a list, or an element or another value, have the same
names (#1225). -/
def viewParameters : Name → List (List Formal)
  | "__contains__" => [required ["value"], required ["value"]]
  | "__eq__" | "__ne__" => [required ["rhs"], required ["rhs"]]
  | "fill" => [required ["value"]]
  | "copy_from" => [required ["other"]]
  | "swap_elements" => [required ["a", "b"]]
  | "reverse" | "__len__" => [[]]
  | "__getitem__" => [required ["idx"], unnamed ["slice"]]
  | _ => []

/-- The overloads of the method `m` of a String, or of a literal when
`literal`, each by its parameters. -/
def textParameters (literal : Bool) (m : Name) : List (List Formal) :=
  match m with
  | "count" | "__contains__" => [required ["substr"]]
  | "find" | "rfind" => [required ["substr"] ++ [optional "start"]]
  | "startswith" => [required ["prefix"] ++ [optional "start"]]
  | "endswith" => [required ["suffix"]]
  | "replace" => [required ["old", "new"]]
  | "join" => [required ["elems"]]
  | "ascii_rjust" | "ascii_ljust" | "ascii_center" => [required ["width"] ++ [optional "fillchar"]]
  | "__mul__" => [required ["n"]]
  | "__lt__" | "__le__" | "__gt__" | "__ge__" => [required ["rhs"]]
  | "__eq__" => if literal then [required ["rhs"]] else [required ["rhs"], required ["other"]]
  | "__ne__" => if literal then [required ["rhs"]] else [required ["other"], required ["other"]]
  | "__add__" => [required [if literal then "rhs" else "other"]]
  | "__iadd__" | "__radd__" => [required ["other"]]
  | "removeprefix" => [unnamed ["prefix"]]
  | "removesuffix" => [unnamed ["suffix"]]
  | _ => []

/-- The overloads of the method `m` on a value of the type `t` of the
standard library, each by its parameters; none when the model does not
name them. -/
def libraryMethod (t : Ty) (m : Name) : List (List Formal) :=
  match t with
  | .list _ => listParameters m
  | .array .. => arrayParameters m
  | .listIter _ (.view _) => viewParameters m
  | .string => textParameters false m
  | .str _ => textParameters true m
  | _ => []

/-- The overloads of the getter of a subscript of a value of the type `t` of
the standard library, each by its parameters; none for any other type. -/
def libraryGetter (t : Ty) : List (List Formal) :=
  match t with
  | .list _ | .array .. | .listIter _ (.view _) => libraryMethod t "__getitem__"
  | .num _ => [required ["idx"]]
  | .string | .str _ => [required ["byte"], unnamed ["slice"]]
  | t => if (rangeType? t).isSome then [required ["idx"]] else []

/-- Whether the type `t` of the standard library is known to have no member
`m`, whatever the arguments of a call of it. -/
def lacksMember (t : Ty) (m : Name) : Bool :=
  match t with
  | .list _ => !listAttributes.contains m
  | .string => !stringHasMember m
  | .str _ => !literalHasMember m
  | _ => false

end MojoGrimoire.Check
