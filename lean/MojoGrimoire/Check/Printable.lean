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

/-- Whether the struct `sd` declares a method `m` that fits `Writable`'s,
`def write_to(self, mut w: Some[Writer])`: it takes any writer by position, and
it neither raises nor gives a value. The names of its parameters are free. The other such method is
`write_repr_to`, for `repr`. -/
def writesItself (prog : Program) (sd : StructDecl) (m : Name := "write_to") : Bool :=
  sd.methods.any fun fd => fd.name == m && !fd.raises && fd.result == .noneType &&
    match fd.params with
    | [⟨.read, _, .struct s⟩, ⟨.mutable, _, t⟩] =>
      s == sd.name && t == .struct writerName && !(methodMarkers prog s m).keywordOnly 1
    | _ => false

/-- The method that writes a value of a struct that declares `Writable`
to a `String`, as `print` writes it: its own `write_to` if it fits
(`writesItself`), and otherwise `Writable`'s default. No name of the
program's has a `$`. -/
def writeMethod : Name := "$write_to"

/-- Whether a value of type `t` can be written, `fuel` structs deep: a
number but one of the four-bit format, whose conversion for it is not
there (#1028), a `Bool`, a text, an error, a list or an array whose
elements can be written, or a value of a struct that declares `Writable`,
if it writes itself or every field of it can be written. The value of a
type parameter bound by `Writable` is written as its type writes it
(#1333). -/
def printableIn (prog : Program) : Nat → Ty → Bool
  | _, .num t => t != .special .e2m1fn
  | _, .bool | _, .string | _, .str _ => true
  | _, .listIter (.struct "$text") _ => true
  | n, .list t | n, .array t _ | n, .listIter t (.view _) => printableIn prog n t
  | n, .struct s =>
    Ty.struct s == errorTy prog || conformsTo prog (.struct s) "Writable" &&
      (isArchetype prog s || match n with
        | 0 => false
        | n + 1 => (findStruct prog s).any fun sd =>
          writesItself prog sd || sd.fields.all (printableIn prog n ·.2))
  | _, _ => false
  termination_by n t => (n, sizeOf t)

/-- Whether the prelude can write a value of type `t` as text
(`printableIn`). -/
def printable (prog : Program) (t : Ty) : Bool :=
  printableIn prog (prog.structs.length + 1) t

/-- Whether the writer of a value of type `t` cannot be instantiated: a list
is written by a loop over it, which needs elements that can be copied. An
array needs no copies. -/
def writesUncopyable (prog : Program) : Ty → Bool
  | .list t => copyingOf prog t == .none || writesUncopyable prog t
  | .array t _ => writesUncopyable prog t
  | _ => false

/-- The structs whose writer (`writeMethod`) writing a value of type `t`
calls: its own, or that of its elements. -/
def writtenStructs (prog : Program) : Ty → List Name
  | .list t | .array t _ | .listIter t _ => writtenStructs prog t
  | .struct s => if (findStruct prog s).any fun sd => (findMethod sd writeMethod).isSome then [s] else []
  | _ => []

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

/-- The method that gives a writer one value, once. No program can name it. -/
def writePart : Name := "$write"

/-- The method that gives a writer of any type the values of a `write` (#2056).
No program can name it. -/
def writeAll : Name := "$writeAll"

/-- The statements that write the values `parts` to the writer `w`, one by
one. -/
def writeParts (parts : List Expr) : List Stmt :=
  parts.map fun e => .expr (.method (.var "w") writePart [e])

end MojoGrimoire.Check
