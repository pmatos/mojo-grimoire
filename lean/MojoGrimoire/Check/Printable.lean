import MojoGrimoire.Check.Binary

/-!
`print` and `String` write integers, Booleans, Strings, Error messages,
nested lists or arrays of those, and values of the structs that declare
`Writable` (#1333). Such a struct writes itself with its own `write_to`
when it declares one that fits `Writable`'s (`writesItself`), and
otherwise as `Writable`'s default does: its name, then each field's name
and what the field writes, in parentheses. A raising `write_to` does not
fit, and the default writes the value then.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the struct `sd` declares a `write_to` that fits `Writable`'s,
`def write_to(self, mut w: Some[Writer])`, whose `Writer` is a `String`:
it neither raises nor gives a value. -/
def writesItself (sd : StructDecl) : Bool :=
  sd.methods.any fun fd => fd.name == "write_to" && !fd.raises && fd.result == .noneType &&
    match fd.params with
    | [⟨.read, "self", _⟩, ⟨.mutable, _, .string⟩] => true
    | _ => false

/-- The method that writes a value of a struct that declares `Writable`
to a `String`, as `print` writes it: its own `write_to` if it fits
(`writesItself`), and otherwise `Writable`'s default. No name of the
program's has a `$`. -/
def writeMethod : Name := "$write_to"

/-- Whether the prelude can write a value of type `t` as an element of a
list or an array: a number but one of the four-bit format, whose
conversion for it is not there (#1028). The value of a type parameter bound by `Writable` is
written as its type writes it (#1333). -/
def printableElem (prog : Program) : Ty → Bool
  | .num t => t != .special .e2m1fn
  | .bool | .string | .str _ => true
  | .struct s => Ty.struct s == errorTy prog || (isArchetype prog s && conformsTo prog (.struct s) "Writable")
  | .list t | .array t _ => printableElem prog t
  | _ => false

/-- Whether a value of type `t` can be written, `fuel` structs deep: as an
element (`printableElem`), or a value of a struct that declares
`Writable`, if it writes itself or every field of it can be written. -/
def printableIn (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => printableElem prog t || match t with
    | .struct s => conformsTo prog t "Writable" && (findStruct prog s).any fun sd =>
      writesItself sd || sd.fields.all (printableIn prog n ·.2)
    | _ => false

/-- Whether the prelude can write a value of type `t` as text
(`printableIn`). -/
def printable (prog : Program) (t : Ty) : Bool :=
  printableIn prog (prog.structs.length + 1) t

/-- An empty literal still without an element type in an argument of
`print` leaves its parameter pack unresolved (#1158). A literal expected
as a list or as an `Int` already has its type. A literal that supplies
arguments for a `Bool` initializer fails like a copy (`emptyMisfit`).
Calls resolve their own arguments. -/
def unresolvedPrint : Expr → Bool
  | .list (.struct "$unresolvedMethod") [.place _] => true
  | .list .unknown [] => true
  | .list t es =>
    let u := (elemOf t).toOption.getD .unknown
    es.attach.any fun ⟨e, _⟩ => match e with
      | .list .unknown xs =>
        unresolvedPrint e && emptyMisfit .call "print" u xs != .noMatchingInit .bool
      | _ => unresolvedPrint e
  | .withDrops e .. => unresolvedPrint e
  | _ => false

end MojoGrimoire.Check
