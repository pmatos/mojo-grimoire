import MojoGrimoire.Check.Binding
import MojoGrimoire.Check.OperatorNames
import MojoGrimoire.Core.Library
import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Check.MemberNames
import MojoGrimoire.Check.PointerParameters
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

/-- A parameter of the name `x` that a call may leave out, and that is 0 then. -/
def optionalStart (x : Name) : Formal := ⟨x, .regular, some (.int 0)⟩

/-- The name of the parameter of a form of `resize` that leaves new elements
with no value. -/
def uninitLength : Name := "unsafe_uninit_length"

/-- The parameters of the names `xs`, which only a keyword reaches and a call
may leave out. -/
def keywordOnly (xs : List Name) : List Formal := xs.map fun x => ⟨x, .keyword, some (.bool false)⟩

/-- The one parameter of a form of `any` and `all`, by its name `x`, given by
keyword: the name tells the form for a number from the one for what a loop
walks. -/
def formNamed (x : Name) : List Formal := [⟨x, .keyword, none⟩]

/-- The parameters of the function `f` of `std.math`, by which it is called. -/
def mathParameters : Name → List (List Formal)
  | "sqrt" | "modf" | "frexp" | "log" | "sin" | "cos" => [required ["x"]]
  | "exp" => [required ["x"], required ["x"]]
  | "floor" | "ceil" | "trunc" => [required ["value"]]
  | "isnan" | "isinf" | "isfinite" => [required ["val"]]
  | "copysign" => [required ["magnitude", "sign"]]
  | "remainder" => [required ["x", "y"]]
  | "nextafter" => [required ["arg0", "arg1"]]
  | "fma" => [required ["a", "b", "c"]]
  | "clamp" => [required ["val", "lower_bound", "upper_bound"]]
  | "ceildiv" => [required ["numerator", "denominator"], required ["numerator", "denominator"]]
  | "align_up" | "align_down" => [required ["value", "alignment"]]
  | "isclose" => [required ["a", "b"] ++ keywordOnly ["rtol", "atol", "equal_nan"]]
  | "ldexp" => [required ["x", "exp"]]
  | "gcd" | "lcm" => [unnamed ["m", "n"], unnamed ["s"]]
  | "factorial" => [required ["n"]]
  | "comb" => [required ["n", "k"]]
  | "perm" => [required ["n"] ++ [optional "k"]]
  | "atan2" => [required ["y", "x"]]
  | f => if knownPairFunctions.contains f then [required ["arg0", "arg1"]]
    else if knownFunctions.contains f then [required ["x"]] else []

/-- The parameters of the assert `f` of `std.testing`. -/
def assertParameters : Name → List (List Formal)
  | "assert_equal" => List.replicate 2 (required ["lhs", "rhs"] ++ [optional "msg"] ++ keywordOnly ["location"])
  | "assert_not_equal" => [required ["lhs", "rhs"] ++ [optional "msg"] ++ keywordOnly ["location"]]
  | "assert_true" | "assert_false" => [required ["val"] ++ [optional "msg"] ++ keywordOnly ["location"]]
  | "assert_almost_equal" =>
    [required ["lhs", "rhs"] ++ [optional "msg"] ++ keywordOnly ["rtol", "atol", "equal_nan", "location"]]
  | _ => []

/-- The parameters of the function `f` of `std.bit`, `std.os` or
`std.time`. -/
def systemParameters (f : Name) : List (List Formal) :=
  match f with
  | "getenv" => [required ["name"] ++ [optional "default"]]
  | "setenv" => [required ["name", "value"] ++ [optional "overwrite"]]
  | "unsetenv" => [required ["name"]]
  | "sleep" => [required ["sec"], required ["sec"]]
  | "rotate_bits_left" | "rotate_bits_right" => [required ["x"]]
  | f => if bitFunctions.contains f then [required ["val"]]
    else if clockFunctions.contains f then [[]] else []

/-- The parameters of the function `f` that walks what it is given. The version
that reads its argument and the one that takes it have the same names, and the
model has names for `start` alone of what only a keyword reaches. -/
def iteratorParameters : Name → List (List Formal)
  | "enumerate" => List.replicate 2 (required ["iterable"] ++ keywordOnly ["start"])
  | "map" | "filter" => List.replicate 2 (required ["iterable", "function"])
  | "reversed" => List.replicate 2 (required ["value"])
  | "zip" => List.replicate 2 (unnamed ["iterable"])
  | "iter" => List.replicate 2 (required ["iterable"])
  | "next" => [required ["iterator"]]
  | _ => []

/-- Parameters named `xs` that only a keyword reaches, and that a call must
give. -/
def requiredNames (xs : List Name) : List Formal := xs.map fun x => ⟨x, .keyword, none⟩

/-- The parameters of the function `f` of `std.itertools`. All but `count` and
`repeat` have a form that reads what they walk and one that owns it, with the
same names. -/
def iterationParameters : Name → List (List Formal)
  | "count" => [[optional "start", optional "step"]]
  | "repeat" => [required ["element"] ++ [⟨"times", .keyword, none⟩]]
  | "take" | "drop" => List.replicate 2 (required ["iterable", "count"])
  | "take_while" | "drop_while" => List.replicate 2 (required ["iterable", "predicate"])
  | "cycle" => List.replicate 2 (required ["iterable"])
  | "product" =>
    let names := ["iterable_a", "iterable_b", "iterable_c", "iterable_d"]
    [2, 3, 4].map fun n => required (names.take n)
  | _ => []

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
  | "min" | "max" => [required ["x"], unnamed ["x", "y"], unnamed ["x", "y", "z"]]
  | "abs" => [required ["value"]]
  | "round" => [required ["number"], required ["number", "ndigits"]]
  | "divmod" => [required ["numerator", "denominator"]]
  | "pow" => [required ["base", "exp"], required ["base", "exp", "mod"]]
  | "deinit" => [required ["value"]]
  | "swap" => [required ["lhs", "rhs"]]
  | "any" | "all" => [formNamed "iterable", formNamed "value"]
  | "hex" | "bin" | "oct" => List.replicate 2 (unnamed ["value"] ++ keywordOnly ["prefix"])
  | "repr" => List.replicate 2 (required ["value"])
  | "exit" => [[], required ["code"]]
  | "prefetch" => [required ["addr"]]
  | "unsafe_memcpy" | "unsafe_memmove" => [requiredNames ["dest", "src", "count"]]
  | "unsafe_memset" => [required ["ptr", "value", "count"]]
  | "unsafe_memset_zero" => [required ["ptr", "count"]]
  | "unsafe_memcmp" => [required ["s1", "s2", "count"]]
  | "unsafe_destroy_n" => [required ["pointer", "count"]]
  | "forget_deinit" => [required ["value"]]
  | "unsafe_uninit_move_n" | "unsafe_uninit_copy_n" => [requiredNames ["dest", "src", "count", inBrackets "overlapping"]]
  | "sort" => [required ["span"], required ["span", "cmp_fn"]]
  | "Span" => List.replicate 2 (required ["unsafe_ptr", "length"])
  | f => mathParameters f ++ assertParameters f ++ systemParameters f ++ iteratorParameters f ++ iterationParameters f

/-- Whether every call of the function `f` on blocks of memory gives an argument by
its name, as one of `Dict` does that gives it no types. -/
def namesArguments (f : Name) : Bool :=
  f == "Dict" || blockFunctions.contains f && (libraryFunction f).all (·.any fun p => p.kind == .keyword && p.default.isNone)

/-- The overloads of the method `m` of a list, each by its parameters. -/
def listParameters : Name → List (List Formal)
  | "append" => [unnamed ["value"]]
  | "insert" => [unnamed ["i", "value"]]
  | "__contains__" => [unnamed ["value"]]
  | "__eq__" | "__ne__" | "__iadd__" => [unnamed ["other"]]
  | "__add__" => [required ["other"]]
  | "__mul__" | "__imul__" => [required ["x"]]
  | "deinit_with" => [unnamed ["deinit_func"]]
  | "count" => [required ["value"]]
  | "index" | "try_index" => [required ["value"] ++ [optionalStart "start", optional "stop"]]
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
  | "concat" => [required ["rhs"]]
  | "unsafe_get" => [required ["idx"]]
  | "__getitem__" => [required ["idx"], unnamed ["slice"]]
  | _ => []

/-- The overloads of the method `m` of a tuple that makes another one, each by its
parameters (#1332). -/
def tupleParameters : Name → List (List Formal)
  | "reverse" => [[]]
  | "concat" => [required ["other"]]
  | _ => []

/-- The overloads of the method `m` of a view, each by its parameters. Those
that take a view or a list, or an element or another value, have the same
names (#1225). -/
def viewParameters : Name → List (List Formal)
  | "__contains__" => [required ["value"], required ["value"]]
  | "__eq__" | "__ne__" => [required ["rhs"], required ["rhs"]]
  | "fill" => [required ["value"]]
  | "copy_from" => [required ["other"]]
  | "swap_elements" | "unsafe_swap_elements" => [required ["a", "b"]]
  | "unsafe_get" => [required ["idx"]]
  | "unsafe_subspan" => [requiredNames ["offset", "length"]]
  | "binary_search_by" => [required ["func"]]
  | "reverse" | "as_imm" | "__len__" => [[]]
  | "__getitem__" => [required ["idx"], unnamed ["slice"]]
  | _ => []

/-- The overloads of the method `m` of a String, or of a literal when
`literal`, each by its parameters. -/
def textParameters (literal : Bool) (m : Name) : List (List Formal) :=
  match m with
  | "count" | "__contains__" => [required ["substr"]]
  | "find" | "rfind" => [required ["substr"] ++ [optional "start"]]
  | "startswith" => [required ["prefix"] ++ [optionalStart "start", optional "end"]]
  | "endswith" => [required ["suffix"] ++ [optionalStart "start", optional "end"]]
  | "strip" | "lstrip" | "rstrip" => [[], required ["chars"]]
  | "splitlines" => if literal then [] else [[optional "keepends"]]
  | "replace" => [required ["old", "new"]]
  | "join" => [required ["elems"]]
  | "ascii_rjust" | "ascii_ljust" | "ascii_center" => [required ["width"] ++ [optional "fillchar"]]
  | "__mul__" => [required ["n"]]
  | "__lt__" | "__le__" | "__gt__" | "__ge__" => [required ["rhs"]]
  | "__eq__" => if literal then [required ["rhs"]] else [required ["rhs"], required ["other"]]
  | "__ne__" => if literal then [required ["rhs"]] else [required ["other"], required ["other"]]
  | "__add__" => [required [if literal then "rhs" else "other"]]
  | "__iadd__" | "__radd__" => [required ["other"]]
  | "append" => [required ["codepoint"]]
  | "reserve_bytes" => [unnamed ["new_capacity_bytes"]]
  | "is_codepoint_boundary" => if literal then [] else [required ["index"]]
  | "removeprefix" => [unnamed ["prefix"]]
  | "removesuffix" => [unnamed ["suffix"]]
  | _ => []

/-- The overloads of the method `m` of a number, or of a Boolean when `truth`,
each by its parameters: those of the operators, the other way round and in place
too, and of the functions that ask for one. -/
def numberParameters (truth : Bool) (m : Name) : List (List Formal) :=
  let operators := [BinOp.add, .sub, .mul, .floorDiv, .mod, .div, .pow, .bitAnd, .bitOr, .bitXor, .shiftLeft, .shiftRight]
  let comparisons := [BinOp.eq, .ne, .lt, .le, .gt, .ge]
  let inPlace (op : BinOp) : Name := "__i" ++ ((binaryMethod op).drop 2).toString
  if m == "__pow__" then List.replicate 2 (required ["exp"])
  else if m == "__rpow__" then [required ["base"]]
  else if (operators ++ comparisons).any (binaryMethod · == m) || operators.any (inPlace · == m) || m == "__rfloordiv__" then
    [required ["rhs"]]
  else if operators.any (reflectedMethod · == m) then [required [if truth then "lhs" else "value"]]
  else match m with
    | "__divmod__" => [required ["denominator"]]
    | "__round__" => [[], required ["ndigits"]]
    | _ => []

/-- The overloads of the method `m` on a value of the type `t` of the
standard library, each by its parameters; none when the model does not
name them. -/
def libraryMethod (t : Ty) (m : Name) : List (List Formal) :=
  let writes := m == "write_repr_to" || m == "write_to" && !(t matches .struct _)
  if writes && !(t matches .fn .. | .unknown) then [required ["writer"]] else
  if m == "__hash__" then [required ["hasher"]] else
  match t with
  | .list _ => listParameters m
  | .array .. => arrayParameters m
  | .listIter (.struct "$text") _ => textParameters false m
  | .listIter _ (.view _) => viewParameters m
  | .listIter _ (.pointer ..) => pointerParameters m
  | .string | .struct "StaticString[]" => textParameters false m
  | .str _ => textParameters true m
  | .bool => numberParameters true m
  | .int | .num _ => numberParameters false m
  | t => if isTupleTy t then tupleParameters m else if isOptionalTy t && m == "map" then [required ["mapper"]] else []

/-- The overloads of the getter of a subscript of a value of the type `t` of
the standard library, each by its parameters; none for any other type. -/
def libraryGetter (t : Ty) : List (List Formal) :=
  match t with
  | .string | .str _ | .struct "StaticString[]" | .listIter (.struct "$text") _ => [required ["byte"], unnamed ["slice"]]
  | .list _ | .array .. | .listIter _ (.view _) => libraryMethod t "__getitem__"
  | .num _ => [required ["idx"]]
  | t => if (rangeType? t).isSome then [required ["idx"]] else []

/-- The methods of a list that an array lacks. -/
def listOnly : List Name :=
  ["append", "byte_length", "clear", "count", "extend", "index", "insert", "pop", "reserve", "resize", "reverse",
   "shrink", "swap_elements", "try_index", "unsafe_set"]

/-- Whether the type `t` of the standard library is known to have no member
`m`, whatever the arguments of a call of it. -/
def lacksMember (t : Ty) (m : Name) : Bool :=
  match t with
  | .list _ => (listMembers.kind? m).isNone
  | .array .. => listOnly.contains m
  | .string => !stringHasMember m
  | .str _ => !literalHasMember m
  | _ => false

end MojoGrimoire.Check
