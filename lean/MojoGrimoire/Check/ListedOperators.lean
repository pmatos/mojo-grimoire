import MojoGrimoire.Check.Operators
import MojoGrimoire.Core.WrittenValue

/-!
An operator in a list of traits (#1596).

`&` joins traits in the list of a struct, `struct S(Copyable & Movable)`. It is an
operator there as anywhere else, so with another operand it is an error of its
own: a trait has no `__and__` that takes a type, and neither has a type. The same
holds of every other operator. The declaration keeps such an entry in the order in
which its parts are read, each operand before its operator, and what it is follows
from the types of the values that the operands are.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- A part of an entry of a list of traits that has an operator. -/
inductive ListedPart where
  /-- The name of a trait, a type or a function. -/
  | name (x : Name)
  /-- The generic type of this name, with arguments in brackets. -/
  | applied (x : Name)
  /-- A literal, or a constant whose value is one, of the type of this name. -/
  | literal (type : Name)
  /-- The member of the operand before it. -/
  | member (m : Name)
  /-- The method of an operator that takes the operand before it. -/
  | unary (method : Name)
  /-- The method of an operator that takes the two operands before it. -/
  | binary (method : Name)
  deriving BEq, Repr

/-- The mark and the name that stand for the part `p` in the name of an entry. -/
def ListedPart.spelled : ListedPart → String
  | .name x => "=" ++ x
  | .applied x => "*" ++ x
  | .literal t => "#" ++ t
  | .member m => "." ++ m
  | .unary m => "?" ++ m
  | .binary m => "!" ++ m

/-- The part that `s` stands for (`ListedPart.spelled`). -/
def listedPart? (s : String) : Option ListedPart :=
  let x := (s.drop 1).toString
  match s.toList.head? with
  | some '=' => some (.name x)
  | some '*' => some (.applied x)
  | some '#' => some (.literal x)
  | some '.' => some (.member x)
  | some '?' => some (.unary x)
  | some '!' => some (.binary x)
  | _ => none

/-- The type of the value that a literal of the type named `x` is. -/
def literalNamed (x : Name) : Ty := if x == "String" then .str "" else namedTy x

/-- Whether `t` is the type of the value that the name of a trait is. -/
def isTraitValue (prog : Program) (t : Ty) : Bool :=
  match t with
  | .struct s => (typeValue? s).any fun x => nameKind prog x == .trait
  | _ => false

/-- The methods of the operators on bits. -/
def bitMethods : List Name := [BinOp.bitAnd, .bitOr, .bitXor, .shiftLeft, .shiftRight].map binaryMethod

/-- The type of the value that the operator of the method `m` gives for operands
of the types `a` and `b`, or its error (#1596). Two traits joined by `&` are a
combination of traits, for which the first stands. Two types can be compared. The name of a trait or a type
has no operator of its own (`lackedMethod`), and a value none that takes the
name of a trait or a type: a `Bool` has only one method for it, as a `Float64` has on
bits, and a number several. -/
def listedOperator (prog : Program) (m : Name) (a b : Ty) : Except CheckError Ty :=
  if m == "__and__" && isTraitValue prog a && isTraitValue prog b then .ok a
  else if ["__eq__", "__ne__"].contains m && [a, b].all fun t => isTypeValueTy t && !isTraitValue prog t then .ok .bool
  else if isTypeValueTy a || !hasMethod prog a m then .error (lackedMethod prog a m)
  else if a == b || a.isNum && b.isNum then .ok b
  else .error (if a == .bool || a matches .num (.float ..) && bitMethods.contains m then .typeMismatch a b else .noMatchingMethod m)

/-- The types of the values on the stack after the part `p` of an entry of the struct `s`,
for the types `ts` of those before it, the last first, or the error of the part. The
struct needs itself where it is named, and the name of a function is a value without
operators. -/
def ListedPart.run (prog : Program) (s : Name) (ts : List Ty) : ListedPart → Except CheckError (List Ty)
  | .name x => match nameKind prog x with
    | .unknown => .error (.unknownVariable x)
    | .function | .overloaded => .ok (.fn .nil .noneType .plain :: ts)
    | .generic => if lacksImport x then .error (.unknownVariable x) else .ok (.struct (typeValueName (openTypeName x)) :: ts)
    | _ => if x == s then .error (.recursiveStruct s) else .ok (.struct (typeValueName x) :: ts)
  | .applied x =>
    if nameKind prog x == .trait then .error (.notAList (.struct x))
    else if lacksImport x then .error (.unknownVariable x)
    else .ok (.struct (typeValueName (x ++ "[]")) :: ts)
  | .literal t => .ok (literalNamed t :: ts)
  | .member m => match ts with
    | .struct s :: ts => match typeValue? s with
      | some x => if typeKind? prog x m == some .constant then .ok (namedTy x :: ts)
        else .error ((lackedError? prog x m).getD (.valueAsType m))
      | none => .error (.valueAsType m)
    | t :: _ => .error (.unknownAttribute (typeName t) m)
    | [] => .ok []
  | .unary m => match ts with
    | t :: _ => if isTypeValueTy t || !hasMethod prog t m then .error (lackedMethod prog t m) else .ok ts
    | [] => .ok []
  | .binary m => match ts with
    | b :: a :: ts => (if m == "__contains__" then listedOperator prog m b a else listedOperator prog m a b).map (· :: ts)
    | ts => .ok ts
where
  /-- Whether the generic type `x` is one of a module that the program does not import. -/
  lacksImport (x : Name) : Bool := collectionGenerics.contains x && !prog.imported.contains x

/-- The error of the entry `c` in the list of traits of the struct `s`, if it is one with an operator
(`operatorEntry?`): that of the first part that has one, and a value is no type. A name
of nothing among the arguments of a type comes first. -/
def operatorError? (prog : Program) (s c : Name) : Option CheckError := do
  let (xs, parts, text) ← operatorEntry? c
  if let some x := xs.find? (nameKind prog · == .unknown) then return .unknownVariable x
  match (parts.filterMap listedPart?).foldlM (ListedPart.run prog s) [] with
  | .error e => some e
  | .ok _ => some (.valueAsType text)

end MojoGrimoire.Check
