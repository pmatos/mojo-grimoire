import MojoGrimoire.Check.TypeNames
import MojoGrimoire.Core.Held

/-!
The types whose copies copy their bits, for the elaboration, which makes such
a copy at a last use, and for the evaluation of a store.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether a copy of a value of type `t` copies its bits, given the
structs `known` whose copies do: an `Int`, a `Bool`, a function value,
`None`, a pointer, a view or a `StaticString`, an array of such values, or one of those
structs. A `String` or a list copies its allocation. -/
def bitCopyType (known : List Name) : Ty → Bool
  | .num _ | .bool | .fn .. | .noneType | .listIter .. => true
  | .struct s => s == staticName || known.contains (heldStruct s)
  | .array t _ => bitCopyType known t
  | _ => false

/-- The structs whose copies copy their bits: those with no copy
initializer of their own (`StructDecl.copyInit`) whose fields all do
(`bitCopyType`), whatever their destructors, found by iteration as
`trivialStructs` finds its structs. An `Optional[T]` does when `T` does. -/
def bitCopyStructs (decls : List StructDecl) : List Name :=
  collect decls.length []
where
  collect : Nat → List Name → List Name
    | 0, known => known
    | n + 1, known =>
      let next := decls.filterMap fun sd =>
        if sd.copyInit.isNone && sd.fields.all (fun (_, t) => bitCopyType known
            (match t with | .list u => if isOptionalName sd.name then u else t | t => t)) then some sd.name else none
      if next == known then known else collect n next

/-- The structs of which a program cannot tell a copy from a move: those with no
destructor and no copy or move initializer of their own whose fields are such
values too, found by iteration as `trivialStructs` finds its structs. -/
def quietStructs (decls : List StructDecl) : List Name :=
  trivialStructs (decls.filter fun sd => sd.copyInit.isNone && sd.moveInit.isNone)

/-- Whether a copy of a value of type `t` is a bit copy that a last use
makes rather than moving the value: a struct that is not register-passable
and whose copy copies its bits (`bitCopyStructs`), such as one of `Int`
fields, or of fields of such structs, destructors or not (#1592, #1594).
Any other variable moves at its last use. -/
def bitCopied (prog : Program) : Ty → Bool
  | .struct s => (dataStruct prog s).any fun sd =>
      !passedInRegisters sd && bitCopyType (bitCopyStructs prog.structs) (.struct s)
  | _ => false

end MojoGrimoire.Check
