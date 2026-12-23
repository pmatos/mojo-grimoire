import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Syntax
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Variant

/-!
The types of dictionaries and sets (#1770).

`Dict[K, V]` and `Set[T]` are structs named by the text of the type, like a
type of tuples, whose methods are written in the language itself
(`MojoGrimoire.Parse.DictSource`). A dictionary holds its pairs, each a
`DictEntry[K, V]`, and a set its elements, in a list in the order of the
slots of its hash table, in which they are copied and destroyed. A second
list holds the table (`MojoGrimoire.Interp.TableCalls`), whose operations are
calls that no program can write.
-/

namespace MojoGrimoire.Core

/-- The callee of the dictionary literal `{k₁: v₁, …}`, whose arguments are
all its keys and then all its values, in the order in which they are
evaluated, until their types give the literal's type. -/
def dictCall : Name := "$dict"

/-- The callee of `{e₁, …, eₙ}`, a set literal or, with no elements or where
another type is expected, a construction of that type. -/
def setCall : Name := "$setOf"

/-- The callee of `Set(…)` in a file that imports `Set`, until its arguments
give the type of the set. -/
def setTypeCall : Name := "$Set"

/-- The call that the braces around the keys `ks` with the values `vs`
stand for. -/
def bracesCall (ks vs : List Expr) : Expr :=
  if vs.isEmpty then .call setCall ks else .call dictCall (ks ++ vs)

/-- The callee of `a in b`, whose arguments are its operands, until the
type of `b` gives the method that it calls. -/
def inCall : Name := "$in"

/-- The callee of `a not in b`, which is `not (a in b)`. -/
def notInCall : Name := "$notin"

/-- The method that builds a type of dictionaries or of sets from a
literal. -/
def literalMethod : Name := "$literal"

/-- Whether `t` is a type of dictionaries. -/
def isDictTy : Ty → Bool
  | .struct s => s.startsWith "Dict[" && s.endsWith "]"
  | _ => false

/-- The methods of a dictionary that copy or compare its pairs. -/
def copyingLookups : List Name :=
  ["find", "update", "__or__", "__ior__", "__eq__", "__ne__"]

/-- The methods of a set that take another, which need elements that can be
copied even where they copy none. -/
def copyingSets : List Name :=
  ["update", "union", "intersection", "difference", "symmetric_difference", "intersection_update",
   "difference_update", "symmetric_difference_update", "__or__", "__and__", "__sub__", "__xor__",
   "__ior__", "__iand__", "__isub__", "__ixor__", "__eq__", "__ne__", "__lt__", "__le__", "__gt__",
   "__ge__", "issubset", "issuperset", "isdisjoint"]

/-- Whether the type `t` is one of dictionaries or of sets that has the
method `m` only when what it holds can be copied. -/
def constrainedLookup (t : Ty) (m : Name) : Bool :=
  match t with
  | .struct s => s.startsWith "Dict[" && copyingLookups.contains m || s.startsWith "Set[" && copyingSets.contains m
  | _ => false

/-- Whether the type `t` has the method `m` only with a constraint on what it
holds: a comparison of tuples (#1332), one of variants for equality (#2059), and the methods of a dictionary or a
set that copy or compare what is in it (#1770). -/
def constrainedMethod (t : Ty) (m : Name) : Bool :=
  isTupleTy t && (BinOp.ofMethod m).isSome || constrainedLookup t m || match t with
    | .struct s => isVariantName s && (m == "__eq__" || m == "__ne__")
    | _ => false

/-- The hidden list of the pairs of a dictionary or the elements of a set. -/
def entriesField : Name := "$entries"

/-- The hidden list that holds the hash table. -/
def tableField : Name := "$table"

/-- The place that a reference returned by a method of the dictionary at `p`
points into: the value of one of its pairs. -/
def entryValue (p : Place) : Place := .field (.index (.field p entriesField) (.int 0)) "value"

end MojoGrimoire.Core
