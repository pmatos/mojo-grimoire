import MojoGrimoire.Check.Registers
import MojoGrimoire.Parse.InlineMlir
import MojoGrimoire.Parse.Implicit

/-!
The operations of inline MLIR as inference reads them (#2505), which know the types of what they hold.

An operation on indices becomes a function of numbers on their `Int`s (`MojoGrimoire.Check.indexFunction?`),
each read where it stands. One with an error becomes a call of the name of that error, whose arguments are what
stands before it (`MojoGrimoire.Check.MlirFault`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What says that a constant is in the text of an operation: without a `_type` that gives no index. -/
def mlirPasted : String := "pasted"

/-- The types that the attribute `_type` of an operation may give. -/
def indexResultTypes : List Name := [machineIndexName, "Tuple[" ++ machineIndexName ++ "]"]

/-- The name of the type that the attribute `_type` is, whose type is `t`: that of `None` is its own. -/
def resultType? (t : Option Ty) : Option Name :=
  match t with
  | some (.struct s) => typeValue? s
  | _ => none

/-- The first name that `xs` holds twice. -/
def firstTwice : List String → Option String
  | [] => none
  | x :: xs => match firstTwice xs with
    | some y => if xs.contains x then some x else some y
    | none => if xs.contains x then some x else none

/-- The value that the argument `e` of an operation gives: that of an attribute, or of one given by name. -/
def mlirArgument (e : Expr) : Expr :=
  match splitKeyword e with
  | (some _, v) => v
  | _ => match e with
    | .call f [v] => if (mlirAttributeName? f).isSome then v else e
    | e => e

/-- A call that is the fault `k` of an operation, named `x`, after `before`. -/
def mlirFault (k : MlirFault) (x : String) (before : List (Expr × Option Ty)) : Expr × Option Ty :=
  let held := (before.map (mlirArgument ·.1)).filter fun
    | .call f _ => !isMlirName f
    | _ => true
  (.call (k.mark ++ x.replace "." " ") held, none)

/-- The first fault of the operand `a` by itself: it is given by name, holds an error, cannot be copied, or
is no value of a register. -/
def operandFault? (prog : Program) (a : Expr × Option Ty) : Option (MlirFault × String) :=
  if let some x := (splitKeyword a.1).1 then some (.keyword, x) else
  if a.1 matches .call "$spread" _ then some (.keyword, "*") else
  match a.2 with
  | none => some (.mismatch, "")
  | some t =>
    if a.1 matches .place _ && copyingOf prog t != .implicit then some (.copy, typeName t)
    else if a.1 matches .str _ || returnedInRegisters prog (prog.structs.length + 1) t then none else some (.mismatch, "")

/-- The faults of `as`, from the left, as the first of them with what stands up to it. -/
def firstFault (find : Expr × Option Ty → Option (MlirFault × String)) (before : List (Expr × Option Ty)) :
    List (Expr × Option Ty) → Option (Expr × Option Ty)
  | [] => none
  | a :: as => match find a with
    -- What is given by a name is not read.
    | some (k, x) => some (mlirFault k x (if k == .keyword && x != "" then before else before ++ [a]))
    | none => firstFault find (before ++ [a]) as

/-- The index that the operation `op` of the dialect gives on `operands`: its result where it is a constant. The result of any
other depends on when it is computed (`IndexPhase`), also on operands that are known. -/
def mlirIndexCall (op : Name) (operands : List Expr) : Expr :=
  let known := match operands with
    | [a, b] => do foldedResult? op (← writtenIndex? a) (← writtenIndex? b)
    | _ => none
  if let some n := known then .call machineIndexName [.call (numberCallee (indexMark ++ keptOperation) (.int .int)) [.int (wrap n)]] else
  .call machineIndexName [.call (numberCallee (indexMark ++ op) (.int .int)) (operands.map fun e => .call indexValueName [e])]

/-- The constant of the name `value` in the text of the attribute `_properties`, when `e` is one. -/
def propertyValue? (e : Expr) : Option Expr := match e with
  | .call f [.str s] => if f != mlirEntriesName then none else match mlirAttribute s with
    | .entries es => ((es.lookup "value").bind id).map fun n => .call machineIndexName [.int n]
    | _ => none
  | _ => none

/-- The operation `op` with the arguments `args`, each with its type: the attributes first. The errors come in the order
of `tests/sweep/inline-mlir/README.md`. -/
def mlirOperationCall (prog : Program) (op : String) (args : List (Expr × Option Ty)) : Expr × Option Ty :=
  let named (a : Expr × Option Ty) : Option String := match a.1 with
    | .call f _ => mlirAttributeName? f
    | _ => none
  let attributes := args.filterMap fun a => (named a).map (·, a)
  let operands := args.filter fun a => (named a).isNone
  let value (a : Expr × Option Ty) : Expr := match a.1 with
    | .call _ [e] => e
    | e => e
  if let some x := firstTwice (attributes.map (·.1)) then mlirFault .keyword x [] else
  let all := attributes.map (·.2)
  let attributeFault : Expr × Option Ty → Option (MlirFault × String) := fun a =>
    if named a == some "" then some (.keyword, "") else if a.2.isNone && named a != some "_type" then some (.mismatch, "") else none
  if let some e := firstFault attributeFault [] all then e else
  if operands.any (·.1 == .call mlirUncalled []) then (.call otherMlirName [], some (.struct otherMlirName)) else
  if let some e := firstFault (operandFault? prog) all operands then e else
  let result := attributes.lookup "_type"
  let resultName := result.bind fun a => if a.2 == some .noneType then some "None" else resultType? a.2
  if result.isSome && resultName.isNone then mlirFault .value "_type" args else
  match (op.dropPrefix? "index.").map (·.toString) |>.bind fun op => (indexOperands? op).map (op, ·) with
  | none => mlirFault .keyword op args
  | some (op, count) =>
    if op == failedOperation then mlirFault .keyword op args else
    let isConstant := op == "constant"
    let property := if isConstant then (attributes.lookup "_properties").bind (propertyValue? <| value ·) else none
    let given := attributes.lookup "value"
    let isParameter := given.any fun a => value a == .call mlirParameter []
    let isMlir := given.any fun a => a.2 == some indexTy || a.2 == some (.struct otherMlirName)
    let unusable := isConstant && given.isSome && property.isNone && (isParameter || !isMlir)
    if unusable && result.isNone then mlirFault .mismatch "" args else
    let known := ["_type"] ++ if isConstant then ["value", "_properties"] else []
    if let some (x, _) := attributes.find? (!known.contains ·.1) then mlirFault .keyword x args else
    if operands.length != count || isConstant && property.isNone && (given.isNone || unusable) then mlirFault .count op args else
    if isConstant && property.isNone && given.any (·.2 != some indexTy) then mlirFault .mismatch "" args else
    if operands.any (·.2 != some indexTy) then mlirFault .mismatch "" args else
    if resultName.any (!indexResultTypes.contains ·) then mlirFault .mismatch "" args else
    if isConstant then (property.getD ((given.map value).getD (.int 0)), some indexTy)
    else (mlirIndexCall op (operands.map (·.1)), some indexTy)

/-- The operation of a text with the arguments `args`, each with its type: the parts of the text and the variables
that it names, in order, then the attribute `_type`. -/
def mlirTextCall (prog : Program) (args : List (Expr × Option Ty)) : Expr × Option Ty :=
  let texts := args.filterMap fun (e, _) => match e with
    | .call f [.str s] => if f == mlirTextName then some s else none
    | _ => none
  let given (x : String) := args.find? fun (e, _) => e matches .call _ _ && match e with
    | .call f _ => mlirAttributeName? f == some x
    | _ => false
  let marked := fun (e : Expr) => match e with
    | .call f _ => f == mlirTextName || (mlirAttributeName? f).isSome
    | _ => false
  let operands := args.filter (!marked ·.1)
  if let some e := firstFault (operandFault? prog) [] operands then e else
  let result := given "_type"
  let resultName := result.bind (resultType? ·.2)
  let checked := operands ++ result.toList
  if let some (x, _) := (args.filterMap fun a => (attributeOf? a.1).map (·, a)).find? fun (x, _) => x != "_type" && x != mlirPasted then
    mlirFault .keyword x checked else
  if result.isSome && resultName.isNone then mlirFault .value "_type" checked else
  -- With a constant in the text the type is that of `None`, and what is wrong comes after the types around it.
  let untyped := (given mlirPasted).isSome && result.isNone
  let mlirFault (k : MlirFault) (x : String) (before : List (Expr × Option Ty)) : Expr × Option Ty :=
    if untyped then ((mlirFault .late x []).1, some .noneType) else mlirFault k x before
  match mlirOperation (String.join texts).toList with
  | none => mlirFault .keyword "text" checked
  | some o =>
    match (o.name.dropPrefix? "index.").map (·.toString) |>.bind fun op => (indexOperands? op).map (op, ·) with
    | none => mlirFault .keyword o.name checked
    | some (op, count) =>
      let used := operands.take count
      if o.operands.length != count || operands.any (·.2 != some indexTy) || resultName.any (!indexResultTypes.contains ·) then
        mlirFault .keyword op checked else
      let e := if op == "constant" then (((o.properties.lookup "value").bind id).map fun n => .call machineIndexName [.int n]).getD (.int 0)
        else mlirIndexCall op (used.map (·.1))
      if untyped then (.call noneCall [], some .noneType) else (e, some indexTy)

/-- An operation that the compiler folds, of the arguments `args` of `mlirFolded`: its value where nothing of it runs. -/
def foldedCall (args : List (Expr × Option Ty)) : Expr × Option Ty :=
  let folded (e : Expr) : Expr := .call machineIndexName [.call (numberCallee (indexMark ++ foldedOperation) (.int .int)) [e]]
  match args with
  | [(.int n, _), (.bool still, _), (e, some t)] =>
    if t != indexTy then (e, some t) else
    match still, e with
    | true, _ => (folded (.int n), some t)
    | false, .call _ [v] => (folded v, some t)
    | _, e => (e, some t)
  | _ => (args.getLast?.map (·.1)).elim (.int 0, none) (·, none)

/-- The call `Int(mlir_value=e)`, whose argument is `a`. -/
def indexAsInt (a : Expr × Option Ty) : Expr × Option Ty :=
  if a.2 == some indexTy then (.call indexValueName [a.1], some .int) else mlirFault .init "Int" [a]

/-- The call of the name `f` that inline MLIR is, with its arguments and their types. An attribute has the type of its
value. -/
def mlirCall? (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) :=
  if !f.startsWith "`mlir" then none else
  if let some op := mlirCallee? f then
    some (if f == mlirTextCallee then mlirTextCall prog args.get else mlirOperationCall prog op args.get)
  else if (mlirAttributeName? f).isSome then some (.call f (args.get.map (·.1)), args.get.head?.bind (·.2))
  else if f == mlirValueOf then some (match args.get with
    | [a] => indexAsInt a
    | as => mlirFault .init "Int" as)
  else if f == mlirRebound then args.get.head?.map fun a =>
    if a.2 == some heldIndexTy then (.call heldValueName [a.1], some indexTy) else a
  else if f == mlirCopied then args.get.head?.map fun a =>
    if a.2 == some indexTy then mlirFault .member "copy" [a] else a
  else if f == mlirNoValue then some (mlirFault .init "" args.get)
  else if let some op := mlirInlined? f then some (.call (numberCallee (indexMark ++ op) (.int .int)) (args.get.map (·.1)), some .int)
  else if f == mlirFolded then some (foldedCall args.get)
  else if f == mlirMade then some (mlirFault .init machineIndexName args.get)
  else if f == mlirFailed then some (mlirFault .value "index" [])
  else if f == mlirEntriesName || f == mlirTextName || f == mlirParameter || f == mlirUncalled then some (.call f (args.get.map (·.1)), some (.struct otherMlirName))
  else none

end MojoGrimoire.Parse
