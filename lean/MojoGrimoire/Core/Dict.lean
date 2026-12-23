import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Syntax
import MojoGrimoire.Core.Library

/-!
The types of dictionaries (#1770).

`Dict[K, V]` is a struct named by the text of the type, like a type of
tuples, whose methods are written in the language itself
(`MojoGrimoire.Parse.DictSource`). A dictionary holds its pairs, each a
`DictEntry[K, V]`, in a list in the order of the
slots of its hash table, in which they are copied and destroyed. A second
list holds the table (`MojoGrimoire.Interp.TableCalls`), whose operations are
calls that no program can write.
-/

namespace MojoGrimoire.Core

/-- The callee of the dictionary literal `{k₁: v₁, …}`, whose arguments are
all its keys and then all its values, in the order in which they are
evaluated, until their types give the literal's type. -/
def dictCall : Name := "$dict"

/-- The method that builds a dictionary from a literal. -/
def literalMethod : Name := "$literal"

/-- Whether `t` is a type of dictionaries. -/
def isDictTy : Ty → Bool
  | .struct s => s.startsWith "Dict[" && s.endsWith "]"
  | _ => false

/-- The methods of a dictionary that copy or compare its pairs. -/
def copyingLookups : List Name :=
  ["find", "update", "__or__", "__ior__", "__eq__", "__ne__"]

/-- Whether the type `t` is one of dictionaries that has the method `m` only
when what it holds can be copied. -/
def constrainedLookup (t : Ty) (m : Name) : Bool :=
  match t with
  | .struct s => s.startsWith "Dict[" && copyingLookups.contains m
  | _ => false

/-- Whether the type `t` has the method `m` only with a constraint on what it
holds: a comparison of tuples (#1332), the methods of a dictionary or a
set that copy or compare what is in it (#1770), and the comparisons of a shared
owner (#1822). -/
def constrainedMethod (t : Ty) (m : Name) : Bool :=
  isTupleTy t && (BinOp.ofMethod m).isSome || constrainedLookup t m ||
    isSharedOwner t && (m == "__eq__" || m == "__ne__")

/-- The hidden list of the pairs of a dictionary. -/
def entriesField : Name := "$entries"

/-- The hidden list that holds the hash table. -/
def tableField : Name := "$table"

/-- The place that a reference returned by a method of the dictionary at `p`
points into: the value of one of its pairs. -/
def entryValue (p : Place) : Place := .field (.index (.field p entriesField) (.int 0)) "value"

end MojoGrimoire.Core
