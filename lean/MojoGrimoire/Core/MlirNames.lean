import MojoGrimoire.Core.IndexDialect
import MojoGrimoire.Core.Names
import MojoGrimoire.Core.Pack
import MojoGrimoire.Core.Syntax

/-!
The names under which a program with inline MLIR (#2505) holds what it writes there. Each
holds a blank between backticks, so no program needs one of them.

An operation is a call of the name of its own (`mlirCallee`). Its first arguments are the attributes, each a
call of a name (`mlirAttributeName`), and the rest are the operands.
-/

namespace MojoGrimoire.Core

/-- The name `mlir w` between backticks, as the lexer reads it. -/
def mlirName (w : String) : Name := "`" ++ ("mlir " ++ w).map Name.hidden ++ "`"

/-- Whether `x` is a name that `mlirName` makes. -/
def isMlirName (x : Name) : Bool := x.startsWith "`mlir" && (Name.shown x).startsWith "mlir "

/-- What follows `mlir k` in the name `x`, if it starts so. -/
def mlirNamed? (k : String) (x : Name) : Option String :=
  if x.startsWith "`mlir" then ((Name.shown x).dropPrefix? ("mlir " ++ k)).map (·.toString) else none

/-- The struct that `__mlir_type.index` is. -/
def machineIndexName : Name := "_MlirIndex"

/-- The struct that a type of MLIR of another kind is. -/
def otherMlirName : Name := "_MlirOther"

/-- The struct that the variable of a loop over indices has as its type. -/
def heldIndexName : Name := "_MlirHeld"

/-- The function that gives an index as an `Int`. -/
def indexValueName : Name := "_index_value"

/-- The function that gives the index of a value of the type `heldIndexName`. -/
def heldValueName : Name := "_held_index"

/-- The names of the library that stand for what a call of `f` does, when inline MLIR is written as one. -/
def mlirReaches (f : Name) : List Name :=
  if f.startsWith "`mlir" then [machineIndexName, otherMlirName, indexValueName] else []

/-- The type `__mlir_type.index`. -/
def indexTy : Ty := .struct machineIndexName

/-- The type of the variable of a loop over indices. -/
def heldIndexTy : Ty := .struct heldIndexName

/-- Whether an element of the type `t` that a loop gives is no value of that type for the rest of the program: a
function, or an index (#2505). -/
def standsApart (t : Ty) : Bool := t matches .fn .. || calledTy t || t == indexTy

/-- The callee of a call of the operation `op`. -/
def mlirCallee (op : String) : Name := mlirName ("op " ++ op)

/-- The operation that the callee `f` is, if it is one. -/
def mlirCallee? (f : Name) : Option String := mlirNamed? "op " f

/-- What holds an operation that is a text, `__mlir_op[…]`. -/
def mlirTextCallee : Name := mlirCallee "text"

/-- What an operation has in the place of operands that no call gives it. -/
def mlirUncalled : Name := mlirName "uncalled"

/-- What marks the attribute given for the name `x`, which is empty for one without a name. -/
def mlirAttributeName (x : String) : Name := mlirName ("attribute " ++ x)

/-- The name that the callee `f` marks an attribute with. -/
def mlirAttributeName? (f : Name) : Option String := mlirNamed? "attribute " f

/-- The name of the attribute that the argument `e` of an operation is, if it is one. -/
def attributeOf? : Expr → Option String
  | .call f _ => mlirAttributeName? f
  | _ => none

/-- What holds a text of the brackets of `__mlir_attr` or `__mlir_op`. -/
def mlirTextName : Name := mlirName "text"

/-- What holds the parts of a constant, `__mlir_attr[…]`. -/
def mlirJoined : Name := mlirName "joined"

/-- What holds the constants by name of a text in braces, as that text. -/
def mlirEntriesName : Name := mlirName "entries"

/-- Whether a call of `f` is a part of an operation that nothing evaluates: an attribute or a text. -/
def standsAsWritten (f : Name) : Bool := (mlirAttributeName? f).isSome || f == mlirTextName || f == mlirUncalled

/-- The name of a text that is none of MLIR. -/
def malformedMlir : Name := mlirName "malformed"

/-- The callee of `Int(mlir_value=e)`, whose argument is `e`. -/
def mlirValueOf : Name := mlirName "value"

/-- The callee of the copy `x.copy()` of what may be an index. -/
def mlirCopied : Name := mlirName "copied"

/-- What reads the variable of a loop over indices, `rebind[__mlir_type.index](x)`. -/
def mlirRebound : Name := mlirName "rebound"

/-- The callee of `mlir_value=e` in the call of another number type, which has none. -/
def mlirNoValue : Name := mlirName "no value"

/-- The callee of `__mlir_type.index(…)`, which the type does not take. -/
def mlirMade : Name := mlirName "made"

/-- What stands for a parameter in brackets as the attribute `value`, which is no constant. -/
def mlirParameter : Name := mlirName "parameter"

/-- What stands for an operation without a result in the place of a call that is known. -/
def mlirFailed : Name := mlirName "failed"

/-- What holds an operation that the compiler folds (`foldedIndex?`), after its value and whether nothing of it runs. -/
def mlirFolded : Name := mlirName "folded"

/-- The operation `op` in the place of a call that is known, of a function that the compiler evaluates. -/
def mlirInlined (op : String) : Name := mlirName ("known " ++ op)

/-- The operation that the callee `f` is in the place of such a call. -/
def mlirInlined? (f : Name) : Option String := mlirNamed? "known " f

/-- The number that the integer expression `e` is, if it is written. -/
def writtenInteger? : Expr → Option Int
  | .int n => some n
  | .unary .neg (.int n) => some (-n)
  | .num x => x.toInt?
  | _ => none

/-- The number of the index `e`, if it is a constant that is written, or one that the program makes of its
value. -/
def writtenIndex? : Expr → Option Int
  | .call f [e] => if f == machineIndexName then writtenInteger? e else none
  | .call f [.call _ [], e] => if f == machineIndexName then writtenInteger? e else none
  | _ => none

/-- The constant index `n`. -/
def indexConstant (n : Int) : Expr := .call machineIndexName [.int (wrap n)]

end MojoGrimoire.Core
